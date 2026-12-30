"""Coefficients of linear differential polynomials.

The coefficients are rational functions of the independent variables and
parameters. Kept as SymPy expressions, every step of the reduction had to
bring them into canonical form with ``cancel``, which expands the
expression from scratch and converts it into polynomials and back; that was
almost all of the running time. A :class:`Coeff` keeps them instead as
elements of SymPy's rational function field (``FracField``): numerator and
denominator are expanded, coprime polynomials, so equality and the zero test
are structural and the arithmetic never leaves the polynomials.

Generators of the field are the symbols and the non-rational atoms of the
coefficients (``exp(x)``, ``y**n``, ``f(x)``, ...). They are chosen so that
the field does not miss a relation between them: ``x``, ``sqrt(x)`` and
``1/x**(3/2)`` are all powers of the one generator ``sqrt(x)``, ``exp(2*x)``
is ``exp(x)**2``, and ``y**(n - 1)`` is ``y**n/y``. Trigonometric and hyperbolic
functions are written in ``sin``, ``cos`` (``sinh``, ``cosh``) of one argument
(``sin(2*x)`` is ``2*sin(x)*cos(x)``, ``tan`` is ``sin/cos``), and where the field
has both of a pair, the zero test and comparisons reduce modulo
``cos**2 + sin**2 - 1`` (``cosh**2 - sinh**2 - 1``): a normal form, so that they
are exact (#61). Likewise one square root of a squarefree polynomial
(``sqrt(x**2 + y**2)``) is a generator s, reduced modulo s**2 = x**2 + y**2
there (#176). A float is taken for the
decimal it prints as: ``0.25`` is ``1/4``, ``0.1`` is ``1/10``. A coefficient
containing an algebraic element the field cannot represent faithfully
(``sqrt(2)``, ``I``, ``sqrt((x + 1)**2 y)``) stays a canonical SymPy
expression, as before.

Each computation has its own field (:func:`fresh_field`; a Janet basis
opens one), which only grows while it runs: a new generator gives a new
field, and older elements are lifted into it when they are used. Outside
such a computation a default field is used. A coefficient that meets one of
another field is converted into the current one, so mixing them is correct,
only slower.

>>> from sympy import symbols, exp, sqrt
>>> x, y, n = symbols("x y n")
>>> c = Coeff(x / (x**2 + x))
>>> c
1/(x + 1)
>>> c.diff(x)
-1/(x**2 + 2*x + 1)
>>> Coeff(sqrt(x)) * Coeff(sqrt(x)) == Coeff(x)
True
>>> Coeff(exp(2 * x)) - Coeff(exp(x)) ** 2
0
>>> Coeff(y**n).diff(y) == Coeff(n * y ** (n - 1))
True
>>> Coeff(sqrt(2) * x).is_field, Coeff(sqrt(x + 1)).is_field
(False, True)
>>> with fresh_field():  # one square root per field
...     r = Coeff(sqrt(x**2 + y**2))
...     r * r == Coeff(x**2 + y**2), bool(r * r - x**2 - y**2)
(True, False)
>>> Coeff(0.1 * x + 0.25)
x/10 + 1/4
>>> from sympy import sin, cos
>>> Coeff(sin(2 * x)) == Coeff(2 * sin(x) * cos(x))
True
>>> Coeff(sin(x) ** 2 + cos(x) ** 2 - 1) == Coeff(0)
True
"""

# Coeff's private helpers are applied to other Coeff instances as well
# pylint: disable=protected-access

import operator
from collections.abc import Callable, Iterable, Iterator, Sequence
from contextlib import contextmanager, suppress
from contextvars import ContextVar
from math import comb, gcd, lcm
from typing import Any

import flint
from more_itertools import first
from sympy import (
    Add,
    Basic,
    Derivative,
    Dummy,
    Expr,
    Float,
    Mul,
    Pow,
    Rational,
    S,
    Subs,
    Symbol,
    apart,
    cancel,
    default_sort_key,
    expand_power_exp,
    expand_trig,
    nsimplify,
    sqf_list,
    sympify,
)
from sympy.core.function import AppliedUndef, Function
from sympy.functions.elementary.exponential import ExpBase
from sympy.functions.elementary.hyperbolic import cosh, coth, csch, sech, sinh, tanh
from sympy.functions.elementary.trigonometric import cos, cot, csc, sec, sin, tan
from sympy.polys.domains import QQ, ZZ
from sympy.polys.fields import FracElement, FracField
from sympy.polys.polyerrors import PolynomialError
from sympy.polys.rings import PolyElement

__all__ = [
    "Coeff",
    "fresh_field",
]

# (b, rest): the base and the symbolic part of the exponent of an atom
AtomKey = tuple[Basic, Basic]
# what a Coeff is made from and combined with
type CoeffLike = Coeff | Basic | int


class _UnsupportedError(Exception):
    """The expression contains an atom the field cannot represent."""


class _FieldState:
    """A field and the generators it is built from.

    A generator stands for all powers b**(c*rest) with rational c of a base b
    and a symbolic part rest of the exponent (rest = 1 for a plain atom): the
    generator is b**(rest/L), L the common denominator of all c seen so far,
    and b**(c*rest) is its (c*L)-th power.
    """

    def __init__(self) -> None:
        """An empty field: no generators yet.

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.keys, state.symbols
        ({}, ())
        """
        self.keys: dict[AtomKey, int] = {}  # (b, rest) -> L
        self.symbols: tuple = ()  # the generators as expressions, in field order
        self.field = FracField((Symbol("_delierium_dummy"),), ZZ)
        self.index: dict[Basic, int] = {}  # generator expression -> index
        # (generator expression, variable) -> Coeff
        self.dgen: dict[tuple[Basic, Basic], Coeff] = {}
        # cos**2 + sin**2 - 1, cosh**2 - sinh**2 - 1 of the pairs among the
        # generators, as (index of cos, index of sin, sign): cos**2 = 1 - sign*sin**2
        self.relations: list[tuple[int, int, int]] = []
        # (sin or sinh, u) -> g: sin(k u), cos(k u) are written in sin(g u),
        # cos(g u), g the greatest common divisor of the multiples k seen
        self.trig_base: dict[tuple[Any, Basic], Rational] = {}
        # the square root of a polynomial among the generators: (its index,
        # numerator and denominator of its square), at most one (#176)
        self.root: tuple[int, PolyElement, int] | None = None

    @staticmethod
    def generator(key: AtomKey, L: int) -> Expr:
        """The generator b**(rest/L) of key = (b, rest).

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> _FieldState.generator((x, S.One), 2)
        sqrt(x)
        """
        base, rest = key
        return Pow(base, rest / L)

    def element_of(self, key: AtomKey, c: Rational) -> FracElement:
        """The atom b**(c*rest) as an element of the current field.

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.extend([((x, S.One), Rational(1, 2))])
        True
        >>> state.element_of((x, S.One), Rational(3, 2)).as_expr()
        x**(3/2)
        """
        L = self.keys[key]
        g = self.field.gens[self.index[self.generator(key, L)]]
        return g ** int(c * L)

    def extend(self, atoms: Iterable[tuple[AtomKey, Rational]]) -> bool:
        """Make every (key, c) in atoms representable; True if the field changed.

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.extend([((x, S.One), Rational(1, 2))]), state.symbols
        (True, (sqrt(x),))
        >>> state.extend([((x, S.One), 1)])  # x = sqrt(x)**2 is representable
        False
        """
        roots = {key for key, _ in atoms if key[1] == 1 and key[0].is_Add} - set(self.keys)
        if roots and (len(roots) > 1 or self.root is not None):
            # sqrt(a) sqrt(b) could be in the field: one root only
            raise _UnsupportedError(first(roots)[0])
        changed = False
        # in a fixed order: the order of the generators is the variable order
        # of the polynomial ring, and the cost of the gcds depends on it (a
        # set's order changed with the hash seed: one Janet basis took 8 s to
        # 450 s)
        for key, c in sorted(atoms, key=lambda a: (default_sort_key(a[0]), a[1])):
            L = self.keys.get(key)
            q = Rational(c).q
            if L is None:
                self.keys[key] = q
                changed = True
            elif L % q:
                self.keys[key] = lcm(L, q)
                changed = True
        if changed:
            self._rebuild()
        return changed

    def _rebuild(self) -> None:
        """The generators, the field and the relations from self.keys.

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.keys[(x, S.One)] = 2
        >>> state._rebuild()
        >>> state.symbols, state.index
        ((sqrt(x),), {sqrt(x): 0})
        """
        self.symbols = tuple(self.generator(k, L) for k, L in self.keys.items())
        self.index = {g: i for i, g in enumerate(self.symbols)}
        self.field = FracField(self.symbols or (Symbol("_delierium_dummy"),), ZZ)
        self.relations = self._relations()
        self.root = None
        for (base, rest), L in self.keys.items():
            if rest == 1 and base.is_Add:
                square = _convert(base, self.field) if L == 2 else None
                if square is None or not square.denom.is_ground:
                    raise _UnsupportedError(base)
                self.root = (
                    self.index[self.generator((base, rest), L)],
                    square.numer,
                    int(square.denom.LC),
                )

    @property
    def has_relations(self) -> bool:
        """Whether the zero test needs reduce_numerator (sin and cos, or a
        square root, among the generators).

        >>> _FieldState().has_relations
        False
        """
        return bool(self.relations) or self.root is not None

    def drop_generators(self, generators: Iterable[Expr]) -> None:
        """Remove generators replaced by others (a finer trigonometric base):
        the elements that contain them are converted again when lifted.

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.extend([((sin(x), S.One), 1), ((cos(x), S.One), 1)])
        True
        >>> state.drop_generators([sin(x)])
        >>> state.symbols
        (cos(x),)
        """
        gone = {(g, S.One) for g in generators} & set(self.keys)
        if not gone:
            return
        for key in gone:
            del self.keys[key]
        self._rebuild()
        self.dgen = {k: v for k, v in self.dgen.items() if (k[0], S.One) not in gone}

    def _relations(self) -> list[tuple[int, int, int]]:
        """The pairs (cos, sin) and (cosh, sinh) among the generators:
        (index of cos, index of sin, sign).

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.extend([((sin(x), S.One), 1), ((cos(x), S.One), 1)])
        True
        >>> state.symbols, state._relations()
        ((sin(x), cos(x)), [(1, 0, 1)])
        """
        relations = []
        for g, i in self.index.items():
            for c, s, sign in ((cos, sin, 1), (cosh, sinh, -1)):
                if isinstance(g, c) and s(g.args[0]) in self.index:
                    relations.append((i, self.index[s(g.args[0])], sign))
        return relations

    def reduce_numerator(self, f: FracElement) -> Any:
        """The numerator of f in normal form modulo the relations, every
        cos**(2q + r) written as cos**r (1 - sign*sin**2)**q (unique: the
        relations are a Groebner basis, the pairs being disjoint): 0 iff f is.
        Directly on the terms: PolyElement.rem searches the leading term anew
        for every step, quadratic in the number of terms (#61).

        >>> from sympy import Rational, S, cos, sin, symbols
        >>> x = symbols("x")
        >>> state = _FieldState()
        >>> state.extend([((sin(x), S.One), 1), ((cos(x), S.One), 1)])
        True
        >>> state.reduce_numerator(state.field.from_expr(cos(x) ** 2 + sin(x) ** 2 - 1))
        0
        """
        numer = f.numer
        if not self.has_relations or f.field is not self.field:
            return numer
        if self.root is not None:
            numer = self._reduce_root(numer)
            if not self.relations:
                return numer
        terms = dict(numer)
        for i, j, sign in self.relations:
            if all(e[i] < 2 for e in terms):
                continue
            reduced: dict[tuple[int, ...], Any] = {}
            for e, c in terms.items():
                q, r = divmod(e[i], 2)
                m = list(e)
                m[i] = r
                for k in range(q + 1):
                    t = tuple(m)
                    reduced[t] = reduced.get(t, 0) + c * comb(q, k) * (-sign) ** k
                    m[j] += 2
            terms = {e: c for e, c in reduced.items() if c}
        return numer.ring.from_dict(terms)

    def _reduce_root(self, numer: PolyElement) -> PolyElement:
        """numer modulo s**2 = N/d (s the square root generator), times a
        power of d: linear in s, zero iff numer is zero modulo the relation.

        >>> from sympy import S, symbols
        >>> x, y = symbols("x y")
        >>> state = _FieldState()
        >>> state.extend([((x**2 + y**2, S.One), S.Half), ((x, S.One), 1), ((y, S.One), 1)])
        True
        >>> f = state.field.from_expr(state.symbols[state.root[0]] ** 2 - x**2 - y**2)
        >>> state._reduce_root(f.numer)
        0
        """
        assert self.root is not None
        i, square, d = self.root
        top = max((m[i] for m in numer), default=0) // 2
        if not top:
            return numer
        # by the power of s**2: one product per power, not per term
        groups: dict[int, dict[tuple[int, ...], Any]] = {}
        for m, c in numer.items():
            q, r = divmod(m[i], 2)
            mono = list(m)
            mono[i] = r
            groups.setdefault(q, {})[tuple(mono)] = c * d ** (top - q)
        ring = numer.ring
        result = ring.zero
        power, done = ring.one, 0
        for q in sorted(groups):
            while done < q:
                power, done = power * square, done + 1
            result += ring.from_dict(groups[q]) * power
        return result


def _root_reduced(p: PolyElement, root: tuple[int, PolyElement, int]) -> tuple[PolyElement, int]:
    """(r, k): p = r / d**k modulo s**2 = N/d, r linear in s; root = (index
    of s, N, d).

    >>> from sympy.polys.rings import ring
    >>> R, x, s = ring("x, s", ZZ)
    >>> _root_reduced(s**3 + x, (1, x + 1, 2))
    (x*s + 2*x + s, 1)
    """
    i, square, d = root
    top = max((m[i] for m in p), default=0) // 2
    if not top:
        return p, 0
    groups: dict[int, dict[tuple[int, ...], Any]] = {}
    for m, c in p.items():
        q, r = divmod(m[i], 2)
        mono = list(m)
        mono[i] = r
        groups.setdefault(q, {})[tuple(mono)] = c * d ** (top - q)
    ring = p.ring
    result, power, done = ring.zero, ring.one, 0
    for q in sorted(groups):
        while done < q:
            power, done = power * square, done + 1
        result += ring.from_dict(groups[q]) * power
    return result, top


def _root_normal(f: FracElement) -> FracElement:
    """f in the normal form of the field extended by a square root s
    (s**2 = N/d): numerator linear in s, denominator free of s (multiplied
    by its conjugate). Then equal elements are equal structurally and the
    powers of s do not pile up in the numerators (#176).

    >>> from sympy import sqrt, symbols
    >>> x, y = symbols("x y")
    >>> with fresh_field():
    ...     r = Coeff(sqrt(x**2 + y**2))
    ...     (r * r).as_expr(), (Coeff(1) / (r + 1)).as_expr()
    (x**2 + y**2, (sqrt(x**2 + y**2) - 1)/(x**2 + y**2 - 1))
    """
    state = _state()
    root = state.root
    if root is None or f.field is not state.field:
        return f
    i = root[0]
    numer, denom = f.numer, f.denom
    if all(m[i] < 2 for m in numer) and all(m[i] == 0 for m in denom):
        return f
    d = root[2]
    ring = numer.ring
    a, ka = _root_reduced(numer, root)
    b, kb = _root_reduced(denom, root)
    if any(m[i] for m in b):
        conjugate = ring.from_dict({m: -c if m[i] % 2 else c for m, c in b.items()})
        a, k1 = _root_reduced(a * conjugate, root)
        b, k2 = _root_reduced(b * conjugate, root)
        ka, kb = ka + k1, kb + k2
    # f = (a / d**ka) / (b / d**kb)
    if ka > kb:
        b = b * d ** (ka - kb)
    elif kb > ka:
        a = a * d ** (kb - ka)
    return f.field.new(a, b)


# the field outside of any fresh_field(), shared by all threads
_default = _FieldState()
_current: ContextVar[_FieldState | None] = ContextVar("delierium_coefficient_field", default=None)


def _state() -> _FieldState:
    """The field of the running computation.

    >>> type(_state()).__name__
    '_FieldState'
    """
    return _current.get() or _default


@contextmanager
def fresh_field() -> Iterator[None]:
    """Run a computation in a field of its own.

    Without it, all computations of a process would share one field that
    only grows: arithmetic gets slower with every generator another
    computation added (the catalogue: 90 s shared, 70 s with a field per
    Janet basis), and the order of the generators depends on the history.
    Nested uses and threads each get their own field.

    >>> from sympy import symbols, exp
    >>> x = symbols("x")
    >>> with fresh_field():
    ...     c = Coeff(exp(x))
    ...     print(c.f.field.symbols)
    (exp(x),)
    >>> c * Coeff(x) == Coeff(x * exp(x))  # used outside its field
    True
    """
    token = _current.set(_FieldState())
    try:
        yield
    finally:
        _current.reset(token)


def _is_transcendental_atom(e: Basic) -> bool:
    """Symbols, E, pi and applied functions, also derivatives of unknown
    functions at a point (f'(e t) is Subs(Derivative(f(xi), xi), xi, e t)):
    no algebraic relation with anything else the field contains.

    >>> from sympy import Function, exp, sqrt, symbols
    >>> x, e = symbols("x e")
    >>> f = Function("f")
    >>> [_is_transcendental_atom(a) for a in (x, f(x), exp(x), sqrt(2), f(e * x).diff(x).args[1])]
    [True, True, False, False, True]
    """
    return (
        e.is_Symbol
        or e in (S.Exp1, S.Pi)
        or isinstance(e, (AppliedUndef, Derivative))
        or (isinstance(e, Function) and not isinstance(e, ExpBase))
        or (
            isinstance(e, Subs)
            and isinstance(e.expr, Derivative)
            and isinstance(e.expr.expr, AppliedUndef)
        )
    )


def _atom_key(e: Basic) -> tuple[AtomKey, Rational]:
    """(key, c) with e == b**(c*rest) for key == (b, rest), or _UnsupportedError.

    >>> from sympy import Rational, exp, sqrt, symbols
    >>> x, y, n = symbols("x y n")
    >>> _atom_key(x ** Rational(3, 2)), _atom_key(exp(2 * x)), _atom_key(y**n)
    (((x, 1), 3/2), ((E, x), 2), ((y, n), 1))
    >>> _atom_key(sqrt(2))
    Traceback (most recent call last):
    ...
    delierium.coefficients._UnsupportedError: sqrt(2)
    """
    if isinstance(e, (Pow, ExpBase)):
        base, exp = e.as_base_exp()
        c, rest = exp.as_coeff_Mul(rational=True)
        if rest == 1:
            # a rational power: a root of a transcendental atom, or the
            # square root of a squarefree polynomial (#176)
            if not (_is_transcendental_atom(base) or (c.q == 2 and _is_root_base(base))):
                raise _UnsupportedError(e)
        elif not (_is_transcendental_atom(base) or (base.is_Integer and base > 1) or base.is_Add):
            raise _UnsupportedError(e)
        return (base, rest), c
    if _is_transcendental_atom(e):
        return (e, S.One), S.One
    raise _UnsupportedError(e)


def _is_root_base(e: Basic) -> bool:
    """Whether the square root of e can be a generator: e a sum, a
    polynomial in transcendental atoms without repeated factors (never a
    square in the field, so that 1 and sqrt(e) are linearly independent
    over it and the normal form modulo sqrt(e)**2 = e is exact).

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _is_root_base(x**2 + y**2), _is_root_base(x**2 + 2 * x + 1), _is_root_base(x)
    (True, False, False)
    """
    if not e.is_Add:
        return False
    try:
        atoms: set[tuple[AtomKey, Rational]] = set()
        _collect_atoms(e, atoms)
    except _UnsupportedError:
        return False
    if any(c.q != 1 or c < 0 or key[1] != 1 for key, c in atoms):
        return False
    gens = [key[0] for key, _ in atoms]
    try:
        return all(m == 1 for _, m in sqf_list(e, *gens)[1])
    except PolynomialError:
        return False


def _split_exponent(e: Basic) -> list[Expr] | None:
    """b**(e1 + e2 + ...) as the factors b**e1, b**e2, ..., or None.

    >>> from sympy import symbols
    >>> x, y, n = symbols("x y n")
    >>> _split_exponent(y ** (n - 1)), _split_exponent(x**2)
    ([1/y, y**n], None)
    """
    if isinstance(e, (Pow, ExpBase)):
        base, exp = e.as_base_exp()
        if exp.is_Add:
            return [Pow(base, a, evaluate=False) for a in exp.args]
    return None


def _collect_atoms(e: Basic, atoms: set[tuple[AtomKey, Rational]]) -> None:
    """Add the (key, c) of the atoms of e to atoms.

    >>> from sympy import exp, sqrt, symbols
    >>> x = symbols("x")
    >>> atoms = set()
    >>> _collect_atoms(x**2 * exp(3 * x) + sqrt(x), atoms)
    >>> sorted(atoms, key=str)
    [((E, x), 3), ((x, 1), 1), ((x, 1), 1/2)]
    """
    if e.is_Rational:
        return
    factors = _split_exponent(e)
    if factors is not None:
        for a in factors:
            _collect_atoms(a, atoms)
        return
    if e.is_Add or e.is_Mul:
        for a in e.args:
            _collect_atoms(a, atoms)
    elif e.is_Pow and e.exp.is_Integer:
        _collect_atoms(e.base, atoms)
    else:
        key, c = _atom_key(e)
        atoms.add((key, c))
        if key[1] == 1 and key[0].is_Add:
            # a square root: its square in the generators of the field
            _collect_atoms(key[0], atoms)


def _convert(e: Basic, field: FracField) -> FracElement:  # pylint: disable=too-many-return-statements
    """e as an element of field (whose generators it has).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> with fresh_field():
    ...     field = _to_field(x).field
    ...     _convert(x**2 / 2, field).as_expr()
    x**2/2
    """
    if e.is_Integer:
        return field(int(e))
    if e.is_Rational:
        return field(int(e.p)) / int(e.q)
    if e.is_Add:
        result = field.zero
        for a in e.args:
            result += _convert(a, field)
        return result
    if e.is_Mul:
        result = field.one
        for a in e.args:
            result *= _convert(a, field)
        return result
    if e.is_Pow and e.exp.is_Integer:
        return _convert(e.base, field) ** int(e.exp)
    factors = _split_exponent(e)
    if factors is not None:
        result = field.one
        for a in factors:
            result *= _convert(a, field)
        return result
    return _state().element_of(*_atom_key(e))


# tan, cot, ... in terms of sin and cos (sinh and cosh)
_QUOTIENTS: dict[Any, Callable[[Expr], Expr]] = {
    tan: lambda u: sin(u) / cos(u),
    cot: lambda u: cos(u) / sin(u),
    sec: lambda u: 1 / cos(u),
    csc: lambda u: 1 / sin(u),
    tanh: lambda u: sinh(u) / cosh(u),
    coth: lambda u: cosh(u) / sinh(u),
    sech: lambda u: 1 / cosh(u),
    csch: lambda u: 1 / sinh(u),
}


def _rational_gcd(a: Rational, b: Rational) -> Rational:
    """The greatest common divisor of two rationals: the largest g with a/g
    and b/g integers.

    >>> from sympy import Rational
    >>> _rational_gcd(Rational(2, 3), Rational(1, 2))
    1/6
    """
    return Rational(gcd(a.p * b.q, b.p * a.q), a.q * b.q)


def _trigonometric_normal(e: Expr) -> Expr:
    """tan, cot, sec, csc (and the hyperbolic ones) in sin and cos; sin(k u),
    cos(k u) in sin(g u), cos(g u) (expand_trig), g the greatest common
    divisor of all multiples k of u the field has seen. So sin(2 x) and
    sin(x) cos(x) are in the same generators, related by cos**2 + sin**2 = 1,
    while sin(4 pi x) alone stays one generator. A finer g drops the old
    generators from the field; elements containing them are converted again.

    >>> from sympy import sin, symbols, tan
    >>> x = symbols("x")
    >>> with fresh_field():
    ...     _trigonometric_normal(tan(x)), _trigonometric_normal(sin(2 * x) + sin(x))
    (sin(x)/cos(x), 2*sin(x)*cos(x) + sin(x))
    """
    e = e.replace(lambda f: type(f) in _QUOTIENTS, lambda f: _QUOTIENTS[type(f)](f.args[0]))
    state = _state()
    atoms = []
    for f in e.atoms(sin, cos, sinh, cosh):
        k, u = f.args[0].as_coeff_Mul(rational=True)
        family = sin if isinstance(f, (sin, cos)) else sinh
        atoms.append((f, family, k, u))
        key = (family, u)
        old = state.trig_base.get(key)
        g = abs(k) if old is None else _rational_gcd(old, k)
        if old is not None and g != old:
            pair = (sin, cos) if family is sin else (sinh, cosh)
            state.drop_generators(p(old * u) for p in pair)
        state.trig_base[key] = g
    rule = {}
    for f, family, k, u in atoms:
        m = k / state.trig_base[(family, u)]
        if m != 1:
            d = Dummy()
            rule[f] = expand_trig(type(f)(m * d)).xreplace({d: state.trig_base[(family, u)] * u})
    return e.xreplace(rule) if rule else e


def _derivative_of_compound(e: Basic) -> bool:
    """Whether e is a derivative of an arbitrary function with an argument
    that is not a symbol (d/dx f(y/x)).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> f = Function("f")
    >>> (
    ...     _derivative_of_compound(f(y / x).diff(x, evaluate=False)),
    ...     _derivative_of_compound(f(x).diff(x)),
    ... )
    (True, False)
    """
    return (
        isinstance(e, Derivative)
        and isinstance(e.expr, AppliedUndef)
        and not all(a.is_Symbol for a in e.expr.args)
    )


def _prepare(e: Any) -> Expr:
    # b**(n - 1) -> b**n/b, exp(x + 1) -> E*exp(x), so that the field sees
    # the same generators whatever form the powers come in
    """e for the field: floats as rationals, trigonometric functions in sin and
    cos of common arguments, sums in exponents as products, derivatives of
    arbitrary functions of expressions evaluated.

    >>> from sympy import Function, exp, symbols
    >>> x, y, n = symbols("x y n")
    >>> _prepare(0.25 * x), _prepare(exp(x + 1)), _prepare(y ** (n - 1))
    (x/4, E*exp(x), y**(n - 1))

    f'(y/x) from d/dx f(y/x) and d/dy f(y/x): unevaluated they would be two
    independent generators of the field (symmgrp's determining equations of
    EqWorld 3.6 got rank 0 instead of 1):

    >>> f = Function("f")
    >>> _prepare(f(y / x).diff(x, evaluate=False))
    -y*Subs(Derivative(f(_xi_1), _xi_1), _xi_1, y/x)/x**2
    """
    e = sympify(e)
    compound = [d for d in e.atoms(Derivative) if _derivative_of_compound(d)]
    if compound:
        e = e.xreplace({d: d.doit() for d in compound})
    # a float is taken for the simplest rational within its precision (0.1
    # -> 1/10, not the binary approximation; 1.66666666666667 -> 5/3): the
    # field cannot represent floats, and as expressions they make every
    # comparison slow (Kamke 3.51: 124 s)
    floats = e.atoms(Float)
    if floats:
        e = e.xreplace({f: nsimplify(f, rational=True) for f in floats})
    e = _exponents_in_partial_fractions(e)
    if e.has(sin, cos, tan, cot, sec, csc, sinh, cosh, tanh, coth, sech, csch):
        return expand_power_exp(_trigonometric_normal(e))
    return expand_power_exp(e)


def _exponents_in_partial_fractions(e: Expr) -> Expr:
    """e with every exponent that is a fraction of parameters in partial
    fractions (l/(l + 2) -> 1 - 2/(l + 2)): split into products by
    expand_power_exp, all powers of x are then integer powers of the same
    generators. As l/(l + 2) and 1/(l + 2), x**(l/(l + 2)) and x**(1/(l + 2))
    would be independent generators, and x - x**(l/(l + 2))*x**(2/(l + 2)),
    identically 0, nonzero (issue #120: rank 1 instead of 2).

    >>> from sympy import symbols
    >>> x, l = symbols("x l")
    >>> _exponents_in_partial_fractions(x ** (l / (l + 2)))
    x**(1 - 2/(l + 2))
    >>> _exponents_in_partial_fractions(x ** (l - 1))
    x**(l - 1)
    """
    powers = {}
    for p in e.atoms(Pow):
        exponent = p.exp
        if exponent.is_number or cancel(exponent).as_numer_denom()[1].is_number:
            continue
        main = min(exponent.free_symbols, key=default_sort_key)
        normal = apart(exponent, main).expand()
        if normal != exponent:
            powers[p] = Pow(p.base, normal)
    return e.xreplace(powers) if powers else e


def _to_field(e: Expr) -> FracElement:
    """e (prepared) as an element of the current field, or _UnsupportedError.

    >>> from sympy import exp, symbols
    >>> x = symbols("x")
    >>> with fresh_field():
    ...     _to_field(x**2 + exp(x)).as_expr(), _state().symbols
    (x**2 + exp(x), (exp(x), x))
    """
    atoms: set[tuple[AtomKey, Rational]] = set()
    _collect_atoms(e, atoms)
    state = _state()
    state.extend(atoms)
    return _convert(e, state.field)


def _lift(f: FracElement) -> FracElement:
    """f as an element of the current field.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> with fresh_field():
    ...     f = _to_field(x)
    ...     _ = _to_field(y)  # the field grows
    ...     _lift(f).field is _state().field, _lift(f).as_expr()
    (True, x)
    """
    field = _state().field
    if f.field is field:
        return f
    old = f.field.symbols
    if field.symbols[: len(old)] == old:
        # the field has only been extended: pad the monomials with zeros
        ring = field.ring
        pad = (0,) * (ring.ngens - len(old))

        def padded(p: Any) -> Any:
            return ring.from_dict({m + pad: c for m, c in p.items()})

        return field.raw_new(padded(f.numer), padded(f.denom))
    # a generator has been replaced by a root of it, or f is of another field
    return _to_field(_prepare(f.as_expr()))


def _cancel(e: Expr) -> Expr:
    """cancel(e) with x**(n - 1), x**(-2*n) and the like in powers of x and
    x**n: cancel takes them for independent, and a coefficient that is 0 for
    something else (PZ 3.2.4.173).

    >>> from sympy import symbols
    >>> x, n = symbols("x n")
    >>> e = x ** (-2 * n - 1) * x ** (n + 1) - x ** (-n)
    >>> cancel(e) == 0, _cancel(e)
    (False, 0)
    """
    symbolic: dict[Expr, set[Pow]] = {}
    for power in e.atoms(Pow):
        if power.base.is_Symbol and not power.exp.is_number:
            symbolic.setdefault(power.base, set()).add(power)
    names: dict[Expr, Dummy] = {}
    rule = {}
    for base, powers in symbolic.items():
        if len(powers) < 2:
            continue
        for power in powers:
            factors = []
            for term in Add.make_args(power.exp.expand()):
                k, s = term.as_coeff_Mul()
                factors.append(
                    base**term if s == 1 else names.setdefault(base**s, Dummy(positive=True)) ** k
                )
            rule[power] = Mul(*factors)
    if not rule:
        return cancel(e)
    return cancel(e.xreplace(rule)).xreplace({name: power for power, name in names.items()})


class Coeff:
    """A coefficient: an element of the current rational function field, or,
    if the field cannot represent it, a SymPy expression. As before this
    module, such an expression is brought into canonical form (``cancel``)
    only when needed: for the zero test, a comparison, and by canonical()."""

    __slots__ = ("_canonical", "_expr", "f")
    f: Any  # the field element, or None
    _expr: Any  # the SymPy expression if f is None
    _canonical: bool

    def __init__(self, e: "Coeff | Basic | int" = 0) -> None:
        """e in the field, or as a SymPy expression if the field cannot represent
        it (sqrt(2), I).

        >>> from sympy import sqrt, symbols
        >>> x = symbols("x")
        >>> Coeff(x / (x**2 + x)).is_field, Coeff(sqrt(2) * x).is_field
        (True, False)
        """
        if isinstance(e, Coeff):
            self.f, self._expr, self._canonical = e.f, e._expr, e._canonical
            return
        e = _prepare(e)
        try:
            self.f = _root_normal(_to_field(e))
            self._expr = None
        except _UnsupportedError:
            self.f = None
            self._expr = e
        self._canonical = self.f is not None

    @classmethod
    def _new(cls, f: FracElement | None = None, expr: Expr | None = None) -> "Coeff":
        """A Coeff from a field element or an expression, unchecked.

        >>> from sympy import sqrt, symbols
        >>> x = symbols("x")
        >>> Coeff._new(expr=sqrt(2) * x).as_expr()
        sqrt(2)*x
        """
        new = object.__new__(cls)
        new.f = _root_normal(f) if f is not None else None
        new._expr = expr
        new._canonical = f is not None
        return new

    def canonical(self) -> "Coeff":
        """self, with an expression brought into canonical form.

        >>> from sympy import sqrt, symbols
        >>> x = symbols("x")
        >>> Coeff(sqrt(2) * (x + 1) ** 2 - sqrt(2) * x**2).canonical().as_expr()
        2*sqrt(2)*x + sqrt(2)
        """
        if not self._canonical:
            self._expr = _cancel(self._expr)
            self._canonical = True
            # back into the field where the roots have cancelled (Kepler:
            # (x**2 + y**2)**(3/2) only in some equations), so that the
            # arithmetic with it is no longer on expressions
            with suppress(_UnsupportedError):
                self.f = _to_field(_prepare(self._expr))
        return self

    @property
    def is_field(self) -> bool:
        """Whether the coefficient is an element of the field.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a.is_field
        True
        """
        return self.f is not None

    def as_expr(self) -> Expr:
        """The coefficient as a SymPy expression.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a.as_expr()
        1/(x + 1)
        """
        if self._expr is None:
            self._expr = self.f.as_expr()
        return self._expr

    def _field_element(self) -> FracElement:
        """The field element, lifted into the current field.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a._field_element().as_expr()
        1/(x + 1)
        """
        f = self.f = _lift(self.f)
        return f

    def _common_field_elements(self, other: "Coeff") -> tuple[FracElement, FracElement]:
        """self and other as elements of the same (current) field.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> p, q = a._common_field_elements(b)
        >>> p.field is q.field
        True
        """
        a = self._field_element()
        b = other._field_element()
        if a.field is not b.field:  # lifting b has grown the field
            a = self._field_element()
        return a, b

    def _binary(self, other: CoeffLike, op: Callable[[Any, Any], Any]) -> "Coeff":
        """op(self, other) in the field, or as expressions.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> import operator
        >>> a._binary(b, operator.mul)
        x/(x + 1)
        """
        if not isinstance(other, Coeff):
            other = Coeff(other)
        if self.f is not None and other.f is not None:
            return Coeff._new(f=op(*self._common_field_elements(other)))
        return Coeff._new(expr=op(self.as_expr(), other.as_expr()))

    def __add__(self, other: CoeffLike) -> "Coeff":
        """self + other.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a + b
        (x**2 + x + 1)/(x + 1)
        """
        return self._binary(other, operator.add)

    __radd__ = __add__

    def __sub__(self, other: CoeffLike) -> "Coeff":
        """self - other.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a - b
        (-x**2 - x + 1)/(x + 1)
        """
        return self._binary(other, operator.sub)

    def __rsub__(self, other: CoeffLike) -> "Coeff":
        """other - self.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> 1 - a
        x/(x + 1)
        """
        return self._binary(other, lambda a, b: b - a)

    def __mul__(self, other: CoeffLike) -> "Coeff":
        """self * other.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a * b
        x/(x + 1)
        """
        if isinstance(other, Coeff) and self.f is not None and other.f is not None:
            return Coeff._new(f=_field_mul(*self._common_field_elements(other)))
        return self._binary(other, operator.mul)

    __rmul__ = __mul__

    def __truediv__(self, other: CoeffLike) -> "Coeff":
        """self / other.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a / b
        1/(x**2 + x)
        """
        return self._binary(other, operator.truediv)

    def __pow__(self, n: int) -> "Coeff":
        """self**n.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a**2
        1/(x**2 + 2*x + 1)
        """
        if self.f is not None:
            return Coeff._new(f=self._field_element() ** n)
        return Coeff._new(expr=self._expr**n)

    def __neg__(self) -> "Coeff":
        """-self.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> -a
        -1/(x + 1)
        """
        if self.f is not None:
            return Coeff._new(f=-self.f)
        return Coeff._new(expr=-self._expr)

    def __bool__(self) -> bool:
        """Whether the coefficient is nonzero (modulo cos**2 + sin**2 = 1).

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> from sympy import cos, sin
        >>> bool(a), bool(Coeff(0)), bool(Coeff(cos(x) ** 2 + sin(x) ** 2 - 1))
        (True, False, False)
        """
        if self.f is not None:
            # zero modulo cos**2 + sin**2 - 1 is zero (#61): only here and in
            # comparisons, the arithmetic stays in the field (reducing every
            # result would prevent cancellations: cos**2/cos)
            return bool(_state().reduce_numerator(self._field_element()))
        return self.canonical()._expr != 0

    def __eq__(self, other: object) -> bool:
        """Equality, exact also modulo cos**2 + sin**2 = 1; other may be an int or
        an expression.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> a == Coeff(1 / (x + 1)), Coeff(1) == 1, a == b
        (True, True, False)
        """
        if not isinstance(other, Coeff):
            if isinstance(other, int) and self.f is not None:
                f = self.f
                if f.denom == 1 and f.numer == other:
                    return True
                if not _state().has_relations:
                    return False
            other = Coeff(other)
        if self.f is not None and other.f is not None:
            # field elements are canonical (coprime, normalized sign), so
            # compare them structurally: subtracting would need a gcd
            a, b = self._common_field_elements(other)
            if a == b:
                return True
            return _state().has_relations and not _state().reduce_numerator(a - b)
        return not self - other

    def __hash__(self) -> int:
        """The hash of the canonical expression: equal coefficients, equal hashes.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> hash(a) == hash(Coeff(1 / (x + 1)))
        True
        """
        return hash(self.canonical().as_expr())

    def __str__(self) -> str:
        """The coefficient printed as an expression.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> a, b = Coeff(x / (x**2 + x)), Coeff(x)
        >>> str(a)
        '1/(x + 1)'
        """
        return str(self.as_expr())

    __repr__ = __str__

    def diff(self, *variables: Basic) -> "Coeff":
        """The derivative by the variables, one after the other.

        >>> from sympy import exp, symbols
        >>> x, y = symbols("x y")
        >>> Coeff(x**2 * y).diff(x, y)
        2*x
        """
        result = self
        for v in variables:
            result = result._diff(v)
        return result

    def _diff(self, v: Basic) -> "Coeff":
        """d/dv, in the field: the chain rule over the generators depending on v.

        >>> from sympy import Function, exp, sqrt, symbols
        >>> x = symbols("x")
        >>> Coeff(x * exp(x))._diff(x)
        x*exp(x) + exp(x)
        >>> f = Function("f")
        >>> with fresh_field():
        ...     Coeff(x * f(sqrt(x)))._diff(x).as_expr().has(sqrt(x))
        True
        """
        if self.f is None:
            return Coeff._new(expr=self._expr.diff(v))
        f = self._field_element()
        # the derivatives of the generators depending on v; computing them
        # may add generators, so f is lifted afterwards
        state = _state()
        dgens: list[tuple[Basic, Coeff | None]] = []
        occurring = [
            g
            for g, dn, dd in zip(f.field.symbols, f.numer.degrees(), f.denom.degrees(), strict=True)
            if dn > 0 or dd > 0
        ]
        for g in occurring:
            if g == v:
                dgens.append((g, None))
            elif not g.is_Symbol and v in g.free_symbols:
                d = state.dgen.get((g, v))
                if d is None:
                    d = state.dgen[(g, v)] = Coeff(g.diff(v))
                if d.f is None:
                    return Coeff._new(expr=self.as_expr().diff(v))
                dgens.append((g, d))
        if any(g not in state.index for g, _ in dgens):
            # a derivative has replaced a generator x by a root of it (PZ 3.5.3.37)
            return self._diff(v)
        f = self._field_element()
        field = f.field
        result = field.zero
        for g, d in dgens:
            partial = f.diff(field.gens[state.index[g]])
            result += partial if d is None else partial * d._field_element()
        return Coeff._new(f=result)

    def xreplace(self, rule: dict) -> Expr:
        """The expression with the rule applied.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> Coeff(x * y).xreplace({x: 2})
        2*y
        """
        return self.as_expr().xreplace(rule)


def irreducible_factors(p: PolyElement) -> list[PolyElement]:
    """The irreducible nonconstant factors of p, each once; by python-flint
    for integer or rational coefficients (Kamke 6.87: SymPy took 341 s for a
    numerator of 188 terms), else by SymPy.

    >>> from sympy import QQ, symbols
    >>> from sympy.polys.rings import ring
    >>> R, x, y = ring("x, y", QQ)
    >>> sorted(str(f) for f in irreducible_factors((x**2 - y**2) * (2 * x + 1) ** 2 / 3))
    ['2*x + 1', 'x + y', 'x - y']
    """
    ring = p.ring
    if ring.domain not in (ZZ, QQ) or not ring.ngens:
        return [f for f, _ in p.factor_list()[1] if not f.is_ground]
    if ring.domain == QQ:
        p = p.clear_denoms()[1]
    ctx = flint.fmpz_mpoly_ctx.get(("x", ring.ngens), "lex")
    _, factors = ctx.from_dict({m: int(c) for m, c in p.items()}).factor()
    return [
        ring.from_dict({tuple(map(int, m)): ring.domain(int(c)) for m, c in f.to_dict().items()})
        for f, _ in factors
        if not f.is_constant()
    ]


def resultant(p: PolyElement, q: PolyElement, i: int) -> PolyElement:
    """The resultant of p and q (integer coefficients) in the i-th
    generator, by python-flint.

    >>> from sympy import ZZ
    >>> from sympy.polys.rings import ring
    >>> R, x, y = ring("x, y", ZZ)
    >>> resultant(x**2 - y, x - 1, 0)
    -y + 1
    """
    ring = p.ring
    ctx = flint.fmpz_mpoly_ctx.get(("x", ring.ngens), "lex")
    r = ctx.from_dict({m: int(c) for m, c in p.items()}).resultant(
        ctx.from_dict({m: int(c) for m, c in q.items()}), i
    )
    return ring.from_dict({tuple(map(int, m)): ring.domain(int(c)) for m, c in r.to_dict().items()})


def _to_flint(ctx: Any, p: PolyElement) -> Any:
    """p (integer coefficients) as a python-flint polynomial in ctx.

    >>> from sympy.polys.rings import ring
    >>> R, x, y = ring("x, y", ZZ)
    >>> ctx = flint.fmpz_mpoly_ctx.get(("x", 2), "lex")
    >>> _from_flint(R, _to_flint(ctx, 2 * x * y - 3)) == 2 * x * y - 3
    True
    """
    if _FLINT_GROUND:
        return ctx.from_dict(p)
    return ctx.from_dict({m: int(c) for m, c in p.items()})


def _from_flint(ring: Any, r: Any) -> PolyElement:
    """The python-flint polynomial r in ring (over the integers): from its
    monomials and coefficients, not from_dict, twice as fast (Painlevé VI,
    #176); SymPy's integers are python-flint's unless another ground type
    is chosen."""
    p = ring.zero.copy()
    monoms = [tuple(map(int, m)) for m in r.monoms()]
    coeffs = r.coeffs() if _FLINT_GROUND else [ZZ(int(c)) for c in r.coeffs()]
    p.update(zip(monoms, coeffs, strict=True))
    return p


_FLINT_GROUND = ZZ.dtype is flint.fmpz


def cofactors(a: Coeff, b: Coeff) -> tuple[Coeff, Coeff]:
    """a/g and b/g, g the gcd of polynomials a and b (by python-flint); a and
    b unchanged unless both are nonconstant polynomials over the integers.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> [c.as_expr() for c in cofactors(Coeff(x**2 * y - y), Coeff(2 * x + 2))]
    [x*y - y, 2]
    """
    if a.f is None or b.f is None:
        return a, b
    f, g = a._common_field_elements(b)  # pylint: disable=protected-access
    ring = f.field.ring
    if (
        ring.domain != ZZ
        or f.denom != ring.one
        or g.denom != ring.one
        or f.numer.is_ground
        or g.numer.is_ground
    ):
        return a, b
    ctx = flint.fmpz_mpoly_ctx.get(("x", ring.ngens), "lex")
    p, q = _to_flint(ctx, f.numer), _to_flint(ctx, g.numer)
    d = p.gcd(q)
    if d.is_one():
        return a, b

    def back(r: Any) -> Coeff:
        return Coeff._new(f=f.field.raw_new(_from_flint(ring, r), ring.one))

    return back(p / d), back(q / d)


def _field_mul(f: FracElement, g: FracElement) -> FracElement:
    """f * g, elements of the same field; large numerators and denominators
    multiplied by python-flint (EqWorld 3.32: SymPy took 55 s of 65).

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> field = FracField((x, y), ZZ)
    >>> f, g = field.from_expr((x + y) ** 30 / x), field.from_expr((x - y) ** 30 / y)
    >>> _field_mul(f, g) == f * g
    True
    """
    ring = f.field.ring
    small = len(f.numer) * len(g.numer) + len(f.denom) * len(g.denom) < 1000
    if small or ring.domain != ZZ:
        return f * g
    ctx = flint.fmpz_mpoly_ctx.get(("x", ring.ngens), "lex")

    def to_flint(p: PolyElement) -> Any:
        return _to_flint(ctx, p)

    def back(r: Any) -> PolyElement:
        return _from_flint(ring, r)

    # f and g are in lowest terms: after the cross gcds so is the product, no
    # cancel of the (large) product (Painlevé V: 37 s in this product)
    a, b, c, d = map(to_flint, (f.numer, f.denom, g.numer, g.denom))
    g1, g2 = a.gcd(d), c.gcd(b)
    numer, denom = back((a / g1) * (c / g2)), back((b / g2) * (d / g1))
    if denom.LC < 0:
        numer, denom = -numer, -denom
    return f.field.raw_new(numer, denom)


def primitive(coeffs: Sequence[Coeff]) -> list[Coeff] | None:
    """coeffs times a common factor: coprime polynomials, the first one with
    a positive leading coefficient, so that proportional lists give the same
    result. None unless all of them are field elements.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> primitive([Coeff(-2 * x / (a + 1)), Coeff(4 / (a + 1)), Coeff(6 * x**2)])
    [x, -2, -3*a*x**2 - 3*x**2]
    """
    if any(c.f is None for c in coeffs):
        return None
    fs = [c._field_element() for c in coeffs]
    field = _state().field
    fs = [_lift(f) for f in fs]  # a later lift may have grown the field
    ring = field.ring
    # in python-flint: SymPy's exact division searches the leading term anew
    # in every step (EqWorld 3.32: 99 s of 143), its gcd is orders of magnitude
    # slower (Kamke 6.219: 301 s, 1.7 s with flint)
    ctx = flint.fmpz_mpoly_ctx.get(("x", ring.ngens), "lex")

    def to_flint(p: PolyElement) -> Any:
        return _to_flint(ctx, p)

    numers = [to_flint(f.numer) for f in fs]
    denoms = [to_flint(f.denom) for f in fs]
    den = ctx.from_dict({(0,) * ring.ngens: 1})
    for d in denoms:
        if not d.is_one():
            den = den * d / den.gcd(d)
    flint_nums = [n * (den / d) for n, d in zip(numers, denoms, strict=True)]
    content = ctx.from_dict({})
    for n in flint_nums:
        content = content.gcd(n)
        if content.is_one():
            break
    if not content.is_one() and not content.is_zero():
        flint_nums = [n / content for n in flint_nums]
    nums = [_from_flint(ring, n) for n in flint_nums]
    if ring.domain.is_negative(nums[0].LC):
        nums = [-n for n in nums]
    return [Coeff._new(f=field.raw_new(n, ring.one)) for n in nums]


ONE = Coeff(1)
