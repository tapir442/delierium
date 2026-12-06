"""The determining equations as a linear system: their Janet basis
(determining_janet_basis, janet_basis_from_ode(s)), the comparison with
known Janet bases (is_janet_basis_of_ode(s)), and the verification of
given generators (verify_symmetry/ies). The equations themselves come from
delierium.infinitesimals (determining_system).
"""

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any, cast

from sympy import (
    Basic,
    Derivative,
    Dummy,
    Expr,
    Lambda,
    LambertW,
    Pow,
    Subs,
    Symbol,
    cancel,
    default_sort_key,
    diff,
    exp,
    expand,
    expand_log,
    expand_trig,
    log,
    numer,
    powdenest,
    simplify,
    sympify,
    together,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.trigonometric import TrigonometricFunction

from delierium.infinitesimals import (
    InfinitesimalNames,
    Variables,
    _canonical_derivatives_of,
    _exact_numbers,
    _linear_system_odes,
    convert_to_iterable,
    determining_system,
    leading_initial,
)
from delierium.janet_basis import (
    LHDP,
    Dterm,
    JanetBasis,
    LHDPList,
    is_janet_basis_of,
    nonzero_factors,
    reorder,
)
from delierium.matrix_order import Context, Mgrevlex, WeightFunction

__all__ = [
    "VerificationResult",
    "determining_janet_basis",
    "initials",
    "is_janet_basis_of_ode",
    "is_janet_basis_of_odes",
    "janet_basis_from_ode",
    "janet_basis_from_odes",
    "simplified_residue",
    "verify_symmetries",
    "verify_symmetry",
]


def determining_janet_basis(
    equations: Expr | Iterable[Expr],
    dependent: Variables,
    independent: Variables,
    sort_order: WeightFunction = Mgrevlex,
    **limits: Any,
) -> JanetBasis:
    """The Janet basis of the determining equations of the Lie point
    symmetries of a scalar ODE, a system of ODEs, a scalar PDE or a system of PDEs. Its
    unknown functions are the infinitesimals in the order of the
    coordinates: the independent variables, then the dependent ones, written
    as plain symbols (y for y(x)). rank() is the dimension of the symmetry
    algebra (oo if infinite), LieAlgebra.from_janet_basis its structure.

    The Blasius equation has the translation d/dx and the scaling
    x d/dx - y d/dy; y' = y has infinitely many symmetries:

    >>> from sympy import Function, Symbol, diff

    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> blasius = 2 * diff(y, x, 3) + y * diff(y, x, 2)
    >>> determining_janet_basis(blasius, y, x).rank()
    2
    >>> determining_janet_basis(diff(y, x) - y, y, x).rank()
    oo

    limits: timeout, max_order, progress of JanetBasis (#20).
    """
    system, functions, variables = determining_system(equations, dependent, independent)
    return JanetBasis(system, functions, variables, sort_order=sort_order, **limits)


@dataclass
class VerificationResult:
    """The determining equations with a generator substituted: residues
    (simplified, 0 also where they vanish for positive variables and
    parameters, i.e. locally; a residue that is not 0 may still vanish where
    simplification fails to show it), and the assumptions under which the
    determining equations hold: the initials of the equations (the
    coefficients of their highest derivatives) are nonzero. True if every
    residue is 0."""

    generator: tuple[Expr, ...]
    residues: list[Expr]
    assumptions: list[Expr] = field(default_factory=list)

    def __bool__(self) -> bool:
        """Whether every residue vanishes: the generator is a symmetry.

        >>> from sympy import Function, symbols
        >>> x = symbols("x")
        >>> y = Function("y")(x)
        >>> translation, other = verify_symmetries(y.diff(x, 2), y, x, [(1, 0), (0, x**2)])
        >>> bool(translation), bool(other)
        (True, False)
        """
        return all(r == 0 for r in self.residues)

    def nonzero_residues(self) -> list[Expr]:
        """The residues that do not vanish.

        >>> from sympy import Function, symbols
        >>> x = symbols("x")
        >>> y = Function("y")(x)
        >>> (result,) = verify_symmetries(y.diff(x, 2), y, x, [(0, x**2)])
        >>> result.nonzero_residues()
        [2]
        """
        return [r for r in self.residues if r != 0]


def verify_symmetry(
    equations: Expr | Iterable[Expr],
    dependent: Variables,
    independent: Variables,
    generator: Sequence[Any],
) -> VerificationResult:
    """Whether generator is a Lie point symmetry of a scalar ODE, a system
    of ODEs or a scalar PDE: its components (independent variables first,
    then the dependent ones as plain symbols, y for y(x)) substituted into
    the determining equations.

    The Blasius equation: x d/dx - y d/dy is a symmetry, x d/dx + y d/dy is
    not:

    >>> from sympy import Function, Symbol, diff
    >>> x, y_ = Symbol("x"), Symbol("y")
    >>> y = Function("y")(x)
    >>> blasius = diff(y, x, 3) + y * diff(y, x, 2)
    >>> bool(verify_symmetry(blasius, y, x, (x, -y_)))
    True
    >>> result = verify_symmetry(blasius, y, x, (x, y_))
    >>> bool(result), result.nonzero_residues()
    (False, [2*y])
    """
    return verify_symmetries(equations, dependent, independent, [generator])[0]


def verify_symmetries(
    equations: Expr | Iterable[Expr],
    dependent: Variables,
    independent: Variables,
    generators: Iterable[Sequence[Any]],
) -> list[VerificationResult]:
    """verify_symmetry for several generators, computing the determining
    equations once.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> [bool(r) for r in verify_symmetries(y.diff(x, 2), y, x, [(1, 0), (0, x**2)])]
    [True, False]
    """
    eqs = [equations] if isinstance(equations, Basic) else list(equations)
    dep = convert_to_iterable(dependent)
    indep = convert_to_iterable(independent)
    system, functions, variables = determining_system(eqs, dep, indep)
    assumptions = initials(eqs, dep, indep)
    results = []
    for generator in generators:
        components = tuple(_exact_numbers(sympify(c)) for c in generator)
        if len(components) != len(variables):
            raise ValueError(f"{generator}: one component per coordinate {variables}")
        values = dict(zip(variables, components, strict=True))
        solution = {
            f.func: Lambda(f.args, values[v]) for f, v in zip(functions, variables, strict=True)
        }
        substitute = _substitution(dict(zip(functions, components, strict=True)), solution)
        residues = [simplified_residue(substitute(e)) for e in system]
        results.append(VerificationResult(components, residues, assumptions))
    return results


def _substitution(
    components: dict[Expr, Expr], solution: dict[Any, Lambda]
) -> Callable[[Expr], Expr]:
    """e -> e.subs(solution).doit(): the unknown functions (keys of
    components, applied to the coordinates) and their derivatives replaced,
    each derivative of a component computed once for all equations
    (Kadomtsev-Pogutse: 632 equations, 25 s in subs); subs where an
    equation holds them otherwise (Subs, other arguments).

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> X = Function("X")(x)
    >>> substitute = _substitution({X: a * x**2}, {X.func: Lambda((x,), a * x**2)})
    >>> substitute(X.diff(x, 2) + X)
    a*x**2 + 2*a
    """
    derivatives: dict[Expr, Expr] = {}
    functions = [f.func for f in components]

    def substitute(e: Expr) -> Expr:
        if not e.atoms(Subs):
            replacements = {}
            for d in e.atoms(Derivative):
                if d.expr not in components:
                    break
                if d not in derivatives:
                    derivatives[d] = diff(components[d.expr], *d.variable_count)
                replacements[d] = derivatives[d]
            else:
                replaced = e.xreplace(replacements).xreplace(components)
                if not replaced.has(*functions):
                    return replaced
        return e.subs(solution).doit()

    return substitute


def initials(eqs: list[Expr], dep: list[Basic], indep: list[Basic]) -> list[Expr]:
    """The coefficients of the highest derivatives of the equations that are
    not constants: the determining equations divide by them.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> initials([x * y.diff(x, 2) + y, y.diff(x) - 1], [y], [x])
    [x]
    """
    result = []
    for eq in eqs:
        eq = _exact_numbers(_canonical_derivatives_of(eq, dep))  # as determining_condition
        initial = leading_initial(eq, dep, indep)
        if initial is not None and not initial.is_number and initial not in result:
            result.append(initial)
    return result


def simplified_residue(residue: Expr) -> Expr:
    """residue simplified, 0 if it vanishes: simplify(), or else with every
    power b**(s + n), s symbolic and n a number, written as G*b**n, G a new
    symbol for b**s. simplify misses (u + mu)**2*(u + mu)**(nu - 1) -
    (u + mu)**(nu + 1); an identity in the symbols G holds for their values
    too. Last, where the variables and parameters are positive (bases of
    powers taken positive): there the generator is a (local) symmetry.

    >>> from sympy import sqrt, symbols
    >>> x, u, mu, nu = symbols("x u mu nu")
    >>> simplified_residue((u + mu) ** 2 * (u + mu) ** (nu - 1) - (u + mu) ** (nu + 1))
    0
    >>> simplified_residue(sqrt(x**2) - x), simplified_residue(x - 1)
    (0, x - 1)
    >>> from sympy import cos, sin, tan
    >>> simplified_residue(sin(2 * x) * tan(x) + cos(2 * x) - 1)
    0
    """
    residue = simplify(residue)
    if residue == 0:
        return residue
    if expand(numer(together(residue.xreplace(_symbolic_powers(residue))))) == 0:
        return sympify(0)
    # simplify misses sin(2 x) tan(x) + cos(2 x) - 1 (CRC Vol. 2, 18.1)
    if residue.has(TrigonometricFunction) and simplify(expand_trig(residue)) == 0:
        return sympify(0)
    # symmetries are local: where the variables and parameters are positive,
    # Abs(y) = y and ((f*g)**(1/n))**n = f*g (Kamke 1.57, 1.552)
    positive = {z: Dummy(z.name, positive=True) for z in residue.free_symbols}
    local = powdenest(residue.xreplace(positive), force=True)
    if simplify(local) == 0 or simplify(_lambert_w_rewritten(local)) == 0:
        return sympify(0)
    return residue


def _symbolic_powers(residue: Expr) -> dict[Expr, Expr]:
    """Every power b**e with a symbolic exponent as G*b**k, k a number and G a
    new symbol shared by the powers of b whose exponents differ by numbers:
    e.g. (x + l)**((3 n + 1)/(n + 1)) and (x + l)**(2 (2 n + 1)/(n + 1)),
    whose exponents differ by 1 only over a common denominator (#184).

    >>> from sympy import symbols
    >>> x, n = symbols("x n")
    >>> p, q = x ** ((3 * n + 1) / (n + 1)), x ** (2 * (2 * n + 1) / (n + 1))
    >>> r = _symbolic_powers(p * x - q)
    >>> (r[p] * x - r[q]).expand()
    0
    """
    exponents: dict[Expr, list[tuple[Expr, Dummy]]] = {}
    powers = {}
    for p in sorted(residue.atoms(Pow), key=default_sort_key):
        if p.exp.is_number:
            continue
        n, s = p.exp.as_coeff_Add()
        known = exponents.setdefault(p.base, [])
        for e, g in known:
            k = cancel(p.exp - e)
            if k.is_number:
                powers[p] = g * p.base**k
                break
        else:
            g = Dummy()
            known.append((s, g))
            powers[p] = g * p.base**n
    return powers


def _lambert_w_rewritten(expr: Expr) -> Expr:
    """expr with the identities of W = LambertW(z), W exp(W) = z (principal
    branch, z > 0): log(W) = log(z) - W, exp(W) = z/W, logarithms of
    products expanded (positive arguments). Kamke 1.565 (#77).

    >>> from sympy import LambertW, exp, log, symbols
    >>> x = symbols("x")
    >>> (
    ...     _lambert_w_rewritten(log(LambertW(x)) + LambertW(x) - log(x)),
    ...     _lambert_w_rewritten(exp(LambertW(x))),
    ... )
    (0, x/LambertW(x))
    """
    if not expr.has(LambertW):
        return expr
    expr = expand_log(expr, force=True)
    expr = expr.replace(
        lambda e: isinstance(e, log) and isinstance(e.args[0], LambertW),
        lambda e: log(e.args[0].args[0]) - e.args[0],
    )
    expr = expr.replace(
        lambda e: isinstance(e, exp) and isinstance(e.args[0], LambertW),
        lambda e: e.args[0].args[0] / e.args[0],
    )
    return expand_log(expr, force=True)


def janet_basis_from_ode(  # pylint: disable=keyword-arg-before-vararg,unused-argument
    ode: Expr,
    dependent: Expr,
    independent: Symbol,
    sort_order: WeightFunction = Mgrevlex,
    infinitesimals: InfinitesimalNames = None,
    *args: object,
    **kw: object,
) -> LHDPList:
    """The Janet basis of the determining equations of the ODE, in y(x).

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> len(janet_basis_from_ode(y.diff(x, 2), y, x))
    6
    """
    return janet_basis_from_odes([ode], [dependent], [independent], sort_order, infinitesimals)


def _back_substituted(
    janet: JanetBasis, back: Mapping[Basic, Basic], sort_order: WeightFunction
) -> LHDPList:
    """The elements of a Janet basis as LHDPs, with the symbols standing for
    the dependent variables replaced back by them (back: symbol -> function).

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> from delierium.infinitesimals import _linear_system_ode
    >>> system, functions, variables, ys = _linear_system_ode(y.diff(x, 2), y, x)
    >>> basis = _back_substituted(JanetBasis(system, functions, variables), {ys: y}, Mgrevlex)
    >>> basis[-1]
    D(Y(y(x), x), (x, 2))
    """

    def back_substitute(e: Expr) -> Expr:
        return e.xreplace(back)

    ctx = Context(
        dependent=[back_substitute(v) for v in janet.context.dependent],
        independent=[back_substitute(v) for v in janet.context.independent],
        weight=sort_order,
    )
    res = []
    for lhdp in janet.S:
        p = []
        for term in lhdp.terms:
            coeff = back_substitute(term.coeff.as_expr())
            d = back_substitute(term.derivative)
            p.append(Dterm(derivative=d, coeff=coeff, context=ctx))
        res.append(LHDP(e=0, context=ctx, dterms=p))

    def assumptions() -> tuple[list[Expr], list[list[Expr]], list[Expr]]:
        return (
            nonzero_factors([back_substitute(f) for f in janet.assumed_nonzero()]),
            janet.parameter_conditions(),
            [back_substitute(f) for f in janet.singular_loci()],
        )

    return LHDPList(reorder(res, context=ctx), assumptions)


def janet_basis_from_odes(  # pylint: disable=keyword-arg-before-vararg,unused-argument
    eqs: list[Expr],
    dependent: Variables,
    independent: Variables,
    sort_order: WeightFunction = Mgrevlex,
    infinitesimals: InfinitesimalNames = None,
    *args: object,
    **kw: object,
) -> LHDPList:
    """Janet basis of the determining equations of a system of ODEs, see
    overdetermined_system_odes.

    Free particle in the plane, x'' = y'' = 0; its 15 point symmetries
    (sl(4)) are the solutions of these 18 equations:

    >>> from sympy import Function, Symbol, diff

    >>> t = Symbol("t")
    >>> x, y = Function("x")(t), Function("y")(t)
    >>> B = janet_basis_from_odes([diff(x, t, 2), diff(y, t, 2)], [x, y], [t])
    >>> len(B)
    18
    >>> for _ in B[:4]:
    ...     print(_)
    D(Y(x(t), y(t), t), t, (y(t), 2))
    D(Y(x(t), y(t), t), x(t), (y(t), 2))
    D(Y(x(t), y(t), t), (y(t), 3))
    D(T(x(t), y(t), t), (t, 2)) + (-2) * D(Y(x(t), y(t), t), t, y(t))
    """
    system, inf, variables, to_symbol = _linear_system_odes(
        eqs, dependent, independent, infinitesimals
    )
    janet = JanetBasis(system, inf, variables, sort_order=sort_order)
    return _back_substituted(janet, {v: k for k, v in to_symbol.items()}, sort_order)


def is_janet_basis_of_ode(
    B: Iterable[Expr | LHDP],
    ode: Expr,
    dependent: Expr,
    independent: Symbol,
    sort_order: WeightFunction = Mgrevlex,
    infinitesimals: InfinitesimalNames = None,
    dependent_order: Sequence[Expr | str] | None = None,
    independent_order: Sequence[Basic | str] | None = None,
) -> bool:
    """Check whether B is the Janet basis of the determining equations of ode.

    B is written in the infinitesimals X(y, x), Y(y, x) of a plain symbol y
    named like the dependent variable, so that diff gives partial derivatives
    (with y(x) in place of y, diff(Y, x) would be the total derivative).
    LHDPs as returned by janet_basis_from_ode are accepted as well, see
    is_janet_basis_of.

    The ranking is given by sort_order and, highest first, by
    dependent_order (the infinitesimals, e.g. [Y, X]) and independent_order
    (e.g. [ys, x]); the default is the one of janet_basis_from_ode,
    [X, Y] and [x, y]. Infinitesimals may be given by name as well.

    >>> from sympy import Function, Symbol, diff

    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> # Schwarz, Example 5.17
    >>> d1, d2 = diff(y, x), diff(y, x, 2)
    >>> ode = 8 * x * d2 * y**6 - 9 * x**5 * d1**4 - 16 * x * d1**2 * y**5 + 16 * d1 * y**6
    >>> ys = Symbol("y")
    >>> X, Y = Function("X")(ys, x), Function("Y")(ys, x)
    >>> B = [
    ...     diff(Y, ys, 2) - 2 * diff(Y, ys) / ys + 2 * Y / ys**2,
    ...     diff(X, x) - 3 * diff(Y, ys) / 2 - 2 * X / x + 3 * Y / ys,
    ...     diff(X, ys),
    ...     diff(Y, x),
    ... ]
    >>> is_janet_basis_of_ode(B, ode, y, x)
    True
    >>> is_janet_basis_of_ode(janet_basis_from_ode(ode, y, x), ode, y, x)
    True
    >>> is_janet_basis_of_ode(B[1:], ode, y, x)
    False

    With Y ranked above X and y above x, Y_y leads instead of X_x:

    >>> B2 = [
    ...     diff(X, x, 2) - 2 * diff(X, x) / x + 2 * X / x**2,
    ...     diff(Y, ys) - 2 * diff(X, x) / 3 + 4 * X / (3 * x) - 2 * Y / ys,
    ...     diff(X, ys),
    ...     diff(Y, x),
    ... ]
    >>> is_janet_basis_of_ode(B2, ode, y, x)
    False
    >>> is_janet_basis_of_ode(B2, ode, y, x, dependent_order=[Y, X], independent_order=[ys, x])
    True
    >>> is_janet_basis_of_ode(B2, ode, y, x, dependent_order=["Y", "X"], independent_order=[y, x])
    True
    """
    return is_janet_basis_of_odes(
        B,
        [ode],
        [dependent],
        [independent],
        sort_order,
        infinitesimals,
        dependent_order,
        independent_order,
    )


def is_janet_basis_of_odes(
    B: Iterable[Expr | LHDP],
    eqs: list[Expr],
    dependent: Variables,
    independent: Variables,
    sort_order: WeightFunction = Mgrevlex,
    infinitesimals: InfinitesimalNames = None,
    dependent_order: Sequence[Expr | str] | None = None,
    independent_order: Sequence[Basic | str] | None = None,
) -> bool:
    """Check whether B is the Janet basis of the determining equations of
    the system of ODEs eqs, see janet_basis_from_odes.

    B is written in infinitesimals T, X, Y, ... of plain symbols named like
    the variables, e.g. T(t, x, y); the order of their arguments does not
    matter. LHDPs as returned by janet_basis_from_odes are accepted as well.

    The ranking is given by sort_order and, highest first, by
    dependent_order (the infinitesimals, e.g. [Y, X, T]) and
    independent_order (e.g. [y, x, t]); the default is the one of
    janet_basis_from_odes, [T, X, Y] and [t, x, y]. Infinitesimals may be
    given by name as well.

    Kepler problem in the plane, x'' = -x/r**3, y'' = -y/r**3; its three
    point symmetries are time translation, rotation and the scaling of
    Kepler's third law:

    >>> from sympy import Function, Rational, Symbol, diff

    >>> t = Symbol("t")
    >>> x, y = Function("x")(t), Function("y")(t)
    >>> r3 = (x**2 + y**2) ** Rational(3, 2)
    >>> odes = [diff(x, t, 2) + x / r3, diff(y, t, 2) + y / r3]
    >>> xs, ys = Symbol("x"), Symbol("y")
    >>> T, X, Y = [Function(_)(t, xs, ys) for _ in "TXY"]
    >>> r2 = xs**2 + ys**2
    >>> B = [
    ...     diff(T, t) - 3 * (xs * X + ys * Y) / (2 * r2),
    ...     diff(T, xs),
    ...     diff(T, ys),
    ...     diff(X, t),
    ...     diff(X, xs) - (xs * X + ys * Y) / r2,
    ...     diff(X, ys) - (ys * X - xs * Y) / r2,
    ...     diff(Y, t),
    ...     diff(Y, xs) + (ys * X - xs * Y) / r2,
    ...     diff(Y, ys) - (xs * X + ys * Y) / r2,
    ... ]
    >>> is_janet_basis_of_odes(B, odes, [x, y], [t])
    True
    >>> is_janet_basis_of_odes(B[1:], odes, [x, y], [t])
    False
    >>> is_janet_basis_of_odes(janet_basis_from_odes(odes, [x, y], [t]), odes, [x, y], [t])
    True
    """
    system, inf, variables, to_symbol = _linear_system_odes(
        eqs, dependent, independent, infinitesimals
    )
    ours = {(f.func.__name__, frozenset(f.args)): f for f in inf}

    def normalized(b: Expr | LHDP) -> Expr:
        b = (b.expression() if isinstance(b, LHDP) else b).xreplace(to_symbol)
        return b.xreplace(
            {
                f: ours[key]
                for f in b.atoms(AppliedUndef)
                if (key := (f.func.__name__, frozenset(f.args))) in ours
            }
        )

    def dep_key(f: Expr | str) -> str:
        return f if isinstance(f, str) else f.func.__name__

    def ind_key(v: Basic | str) -> Basic:
        # x, x(t) and "x" all stand for the symbol x
        return (Symbol(v) if isinstance(v, str) else v).xreplace(to_symbol)

    dep = _ranked(dependent_order, inf, dep_key)
    ind = _ranked(independent_order, variables, ind_key)
    return is_janet_basis_of([normalized(b) for b in B], system, dep, ind, sort_order)


def _ranked[T](
    ordering: Iterable[Any] | None, default: list[T], key: Callable[[Any], Any]
) -> list[T]:
    """default, rearranged like ordering; the entries are matched by key.

    >>> _ranked(["b", "a"], [("a", 1), ("b", 2)], key=lambda z: z[0]), _ranked(None, [1], key=str)
    ([('b', 2), ('a', 1)], [1])
    """
    if ordering is None:
        return default
    by_key = {key(item): item for item in default}
    ranked = [by_key.get(key(item)) for item in ordering]
    if None in ranked or len(set(ranked)) != len(default):
        raise ValueError(f"{list(ordering)} is not an ordering of {default}")
    return cast(list[T], ranked)


if __name__ == "__main__":
    import doctest

    doctest.testmod()
