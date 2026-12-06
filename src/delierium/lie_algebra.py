"""Lie algebras of symmetry generators: commutators, structure constants and
the structure derived from them (#11).

A generator is a vector field X = xi^1 d/dz_1 + ... + xi^n d/dz_n on the
coordinates z (independent variables first, then the dependent ones, as in
the symmetry catalogue). From a basis X_1, ..., X_r of a Lie algebra,
`LieAlgebra` computes the structure constants c_ij^k of

    [X_i, X_j] = sum_k c_ij^k X_k

and from them the commutator table, the derived and lower central series,
solvability, nilpotency, the center and the Killing form (Baumann 2.2,
Hydon 5.2, Bluman-Anco 2.5, Schwarz 3.4). The generators can be given; they do
not have to come from delierium (#9).
"""

import random
from collections.abc import Iterable, Iterator, Sequence
from functools import cache, cached_property, reduce
from itertools import combinations_with_replacement, product
from math import prod
from typing import TYPE_CHECKING, Any

from sympy import (
    Derivative,
    Dummy,
    Expr,
    Function,
    Matrix,
    Pow,
    Rational,
    Subs,
    Symbol,
    binomial,
    cancel,
    cos,
    cot,
    count_ops,
    csc,
    denom,
    expand,
    expand_power_exp,
    expand_trig,
    ilcm,
    nan,
    oo,
    sec,
    simplify,
    sin,
    sympify,
    tan,
    together,
    zeros,
    zoo,
)
from sympy import exp as exp_
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import TrigonometricFunction
from sympy.polys.matrices import DomainMatrix

if TYPE_CHECKING:
    from delierium.janet_basis import JanetBasis
    from delierium.lie_algebra_types import LieAlgebraType
    from delierium.optimal_systems import OptimalSystem

__all__ = [
    "LieAlgebra",
    "NotClosedError",
    "VectorField",
]


class NotClosedError(ValueError):
    """The commutator of two generators is not in their span."""


class VectorField:
    """X = sum_i coefficients[i] d/dcoordinates[i].

    >>> x, y = Symbol("x"), Symbol("y")
    >>> rotation = VectorField([-y, x], [x, y])
    >>> rotation(x**2 + y**2)
    0
    >>> rotation
    -y*D(x) + x*D(y)
    """

    def __init__(self, coefficients: Sequence[Any], coordinates: Sequence[Symbol]) -> None:
        """The coefficients, one per coordinate.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> VectorField([-y, x], [x, y]).coefficients
        (-y, x)
        """
        if len(coefficients) != len(coordinates):
            raise ValueError("one coefficient per coordinate")
        self.coefficients = tuple(sympify(c) for c in coefficients)
        self.coordinates = tuple(coordinates)

    def __call__(self, f: Any) -> Expr:
        """X applied to the function f of the coordinates.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> X = VectorField([-y, x], [x, y])
        >>> X(x**2 + y**2), X(x)
        (0, -y)
        """
        f = sympify(f)
        return sum(
            (c * f.diff(z) for c, z in zip(self.coefficients, self.coordinates, strict=True)),
            sympify(0),
        )

    def commutator(self, other: "VectorField") -> "VectorField":
        """[X, Y] with the components X(Y^k) - Y(X^k).

        >>> x, y = Symbol("x"), Symbol("y")
        >>> VectorField([1, 0], [x, y]).commutator(VectorField([x, y], [x, y]))
        D(x)
        """
        if self.coordinates != other.coordinates:
            raise ValueError("vector fields on different coordinates")
        return VectorField(
            [
                cancel(self(b) - other(a))
                for a, b in zip(self.coefficients, other.coefficients, strict=True)
            ],
            self.coordinates,
        )

    def is_zero(self) -> bool:
        """Whether all coefficients vanish.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> VectorField([0, x - x], [x, y]).is_zero(), VectorField([1, 0], [x, y]).is_zero()
        (True, False)
        """
        return all(simplify(c) == 0 for c in self.coefficients)

    def __repr__(self) -> str:
        """The field as a sum of c*D(z).

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> VectorField([-y, 1], [x, y]), VectorField([0, 0], [x, y])
        (-y*D(x) + D(y), 0)
        """
        terms = [
            f"{'' if c == 1 else ('-' if c == -1 else f'{c}*')}D({z})"
            for c, z in zip(self.coefficients, self.coordinates, strict=True)
            if c != 0
        ]
        return " + ".join(terms).replace("+ -", "- ") if terms else "0"


def _parameter_symbols(
    rows: Sequence[Sequence[Expr]], variables: Sequence[Symbol]
) -> tuple[list[list[Expr]], dict[Expr, Expr]]:
    """rows with the irrational parts free of the variables (parameters
    alone) as new symbols, and the map back: p = s**d for a parameter p
    with roots p**(k/d), so that sqrt(f)**2 = f is kept; exp(a), ... one
    symbol each.

    >>> from sympy import exp, sqrt, symbols
    >>> t, f = symbols("t f")
    >>> rows, back = _parameter_symbols([[sqrt(f) * t, f + exp(f)]], [t])
    >>> [[e.xreplace(back) for e in row] for row in rows]
    [[sqrt(f)*t, f + exp(f)]]
    >>> sorted(back.values(), key=str)
    [exp(f), sqrt(f)]
    """
    table: list[list[Expr]] = [[sympify(c) for c in row] for row in rows]
    coordinates = set(variables)

    def irrational(e: Expr) -> bool:
        return (
            not (e.free_symbols & coordinates)
            and bool(e.free_symbols)
            and (isinstance(e, Function) or not e.exp.is_Integer)
        )

    atoms = {e for row in table for c in row for e in c.atoms(Function, Pow) if irrational(e)}
    roots: dict[Symbol, int] = {}
    for e in atoms:
        if isinstance(e, Pow) and e.base.is_Symbol and e.exp.is_Rational:
            roots[e.base] = ilcm(roots.get(e.base, 1), e.exp.q)
    back: dict[Expr, Expr] = {}
    if roots:
        new = {p: Dummy(positive=True) for p in sorted(roots, key=str)}
        table = [
            [c.xreplace({p: s ** roots[p] for p, s in new.items()}) for c in row] for row in table
        ]
        back = {s: p ** Rational(1, roots[p]) for p, s in new.items()}
    atoms = {e for row in table for c in row for e in c.atoms(Function, Pow) if irrational(e)}
    forward = {e: Dummy() for e in sorted(atoms, key=str)}
    table = [[c.xreplace(forward) for c in row] for row in table]
    back.update({d: e.xreplace(back) for e, d in forward.items()})
    return table, back


class _RationalAtPoints:
    """Writes the transcendental functions of a coordinate z in new symbols,
    shared by all coefficients of one linear system:

    - sin(k z), cos(k z), tan, cot, sec, csc (k an integer):
      sin(z) = 2 t/(1 + t**2), cos(z) = (1 - t**2)/(1 + t**2);
    - exp((k + c m) z) and the hyperbolic functions: exp(k z) w**c, w for
      exp(m z);
    - z**(k + c m), m symbolic (a parameter): z**k p**c, p for z**m;

    k a number, c an integer, m free of the coordinates. z, sin(z), cos(z),
    exp(m z), z**m are algebraically independent apart from sin**2 + cos**2 = 1
    (for generic parameters), which the parametrization keeps: an identity in
    z holds iff it holds for z, t, w, p independent. So at random rational
    z, t, w, p the values are rational and every identity among them is kept
    (sin(x)**2*cos(x) + cos(x)**3 = cos(x), sin(2 x) = 2 sin(x) cos(x),
    x**(2 a) = (x**a)**2, x**(a + 1) = x x**a), where independent symbols for
    sin(5/3), cos(5/3) or (8/5)**a, (8/5)**(2 a) would lose them.

    >>> from sympy import exp
    >>> x, a = Symbol("x"), Symbol("a")
    >>> r = _RationalAtPoints([x])
    >>> r(sin(2 * x) + x ** (a + 1) * exp(-2 * a * x))
    _p_x_a*x/_w_x_a**2 + 4*_t_x*(1 - _t_x**2)/(_t_x**2 + 1)**2
    """

    def __init__(self, coordinates: Sequence[Symbol]) -> None:
        """No new symbols yet.

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r.coordinates, r.symbols
        ({x}, {})
        """
        self.coordinates = set(coordinates)
        self.symbols: dict[tuple[Any, ...], Symbol] = {}

    def symbol(self, *key: Any) -> Symbol:
        """The new symbol for key, the same one for the same key.

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r.symbol("t", x), r.symbol("t", x) is r.symbol("t", x)
        (_t_x, True)
        """
        if key not in self.symbols:
            self.symbols[key] = Dummy("_".join(map(str, key)))
        return self.symbols[key]

    def split(self, q: Expr) -> tuple[Expr, Expr, Expr] | None:
        """(k, c, m) with q = k + c m, k a number, c an integer, m free of
        the coordinates and with a positive leading coefficient (so that
        x**(1 - a) and x**(2 - a) share the symbol of x**a), or None.

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r.split(1 + 2 * a), r.split(1 - a), r.split(x + 1)
        ((1, 2, a), (1, -1, a), None)
        """
        k, rest = q.as_coeff_Add()
        c, m = rest.as_coeff_Mul()
        if not c.is_Integer or m.is_Number or m.free_symbols & self.coordinates:
            return None
        if m.could_extract_minus_sign():
            c, m = -c, -m
        return k, c, m

    def __call__(self, e: Expr) -> Expr:
        """e with sin, cos, exp and powers of the coordinates rational in new
        symbols: sin(x) by tan(x/2), exp(q x) by a power of exp(x).

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r(exp(2 * x) + sin(x))
        2*_t_x/(_t_x**2 + 1) + _w_x_1**2
        """
        if not e.has(TrigonometricFunction, HyperbolicFunction, exp_, Pow):
            return e
        e = e.replace(lambda f: isinstance(f, HyperbolicFunction), lambda f: f.rewrite(exp_))
        for f, by in (
            (tan, lambda u: sin(u) / cos(u)),
            (cot, lambda u: cos(u) / sin(u)),
            (sec, lambda u: 1 / cos(u)),
            (csc, lambda u: 1 / sin(u)),
        ):
            e = e.replace(lambda g, f=f: isinstance(g, f), lambda g, by=by: by(g.args[0]))
        e = expand_power_exp(expand_trig(e))
        for z in self.coordinates:
            if e.has(sin(z), cos(z)):
                t = self.symbol("t", z)
                e = e.xreplace({sin(z): 2 * t / (1 + t**2), cos(z): (1 - t**2) / (1 + t**2)})
            e = e.replace(
                lambda g, z=z: self._exponent_of(g, z) is not None,
                lambda g, z=z: self._exponential(g, z),
            )
            e = e.replace(
                lambda g, z=z: isinstance(g, Pow) and g.base == z and self.split(g.exp) is not None,
                lambda g, z=z: self._power(g, z),
            )
        return e

    def _exponent_of(self, g: Expr, z: Symbol) -> Expr | None:
        """q for g = exp(q z), q an integer or k + c m, else None.

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r._exponent_of(exp(3 * x), x), r._exponent_of(exp(x**2), x)
        (3, None)
        """
        if not isinstance(g, exp_):
            return None
        q = g.args[0] / z
        if q.free_symbols & self.coordinates or not (q.is_Integer or self.split(q)):
            return None
        return q

    def _exponential(self, g: Expr, z: Symbol) -> Expr:
        """exp(q z) as a power of a new symbol (times exp(k z)).

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r._exponential(exp(3 * x), x), r._exponential(exp((1 + a) * x), x)
        (_w_x_1**3, _w_x_a*exp(x))
        """
        q = self._exponent_of(g, z)
        assert q is not None
        if q.is_Integer:
            return self.symbol("w", z, 1) ** q
        k, c, m = self.split(q)  # type: ignore[misc]
        return exp_(k * z) * self.symbol("w", z, m) ** c

    def _power(self, g: Expr, z: Symbol) -> Expr:
        """z**(k + c m) as z**k times a power of a new symbol.

        >>> from sympy import exp, sin, symbols
        >>> x, a = symbols("x a")
        >>> r = _RationalAtPoints([x])
        >>> r._power(x ** (1 + a), x)
        _p_x_a*x
        """
        k, c, m = self.split(g.exp)  # type: ignore[misc]
        return z**k * self.symbol("p", z, m) ** c


class LieAlgebra:
    """The Lie algebra spanned by linearly independent vector fields.

    The rotations of the plane and of space:

    >>> x, y, z = Symbol("x"), Symbol("y"), Symbol("z")
    >>> so3 = LieAlgebra([[0, -z, y], [z, 0, -x], [-y, x, 0]], [x, y, z])
    >>> so3.commutator_table()
    Matrix([
    [  0, -X3,  X2],
    [ X3,   0, -X1],
    [-X2,  X1,   0]])
    >>> so3.is_solvable(), so3.is_semisimple()
    (False, True)

    The symmetries d/dx, x d/dx + y d/dy of y'' = y'**2 / y (dimension 2 is
    always solvable):

    >>> a = LieAlgebra([[1, 0], [x, y]], [x, y])
    >>> a.derived_series()
    [2, 1, 0]
    >>> a.is_solvable(), a.is_abelian(), a.is_nilpotent()
    (True, False, False)
    """

    def __init__(self, generators: Sequence[Any], coordinates: Sequence[Symbol]) -> None:
        """The generators as VectorFields, the basis symbols X1, X2, ...

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.dimension, aff.basis_symbols
        (2, [X1, X2])
        """
        self.coordinates = tuple(coordinates)
        self.generators = [
            g if isinstance(g, VectorField) else VectorField(g, self.coordinates)
            for g in generators
        ]
        self.dimension = len(self.generators)
        self.basis_symbols = [Symbol(f"X{i + 1}") for i in range(self.dimension)]

    @classmethod
    def from_structure_constants(cls, c: Sequence[Sequence[Sequence[Any]]]) -> "LieAlgebra":
        """The abstract Lie algebra with [X_i, X_j] = sum_k c[i][j][k] X_k
        (no generators as vector fields).

        >>> h = LieAlgebra.from_structure_constants(
        ...     [
        ...         [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
        ...         [[0, 0, -1], [0, 0, 0], [0, 0, 0]],
        ...         [[0, 0, 0], [0, 0, 0], [0, 0, 0]],
        ...     ]
        ... )
        >>> h.commutator_table()
        Matrix([
        [  0, X3, 0],
        [-X3,  0, 0],
        [  0,  0, 0]])
        >>> h.is_nilpotent(), h.is_abelian()
        (True, False)
        """
        r = len(c)
        constants = [[[sympify(c[i][j][k]) for k in range(r)] for j in range(r)] for i in range(r)]
        if any(
            constants[i][j][k] != -constants[j][i][k]
            for i in range(r)
            for j in range(r)
            for k in range(r)
        ):
            raise ValueError("structure constants must be antisymmetric: c[i][j] = -c[j][i]")
        algebra = cls([], [])
        algebra.dimension = r
        algebra.basis_symbols = [Symbol(f"X{i + 1}") for i in range(r)]
        algebra.__dict__["structure_constants"] = constants  # the cached_property's value
        return algebra

    @classmethod
    def from_janet_basis(
        cls, janet: "JanetBasis", point: Sequence[Any] | None = None
    ) -> "LieAlgebra":
        """The Lie algebra of the solutions of a Janet basis of determining
        equations, without solving them (#11; Schwarz, Lie's relations,
        Theorems 3.17-3.19). The unknown functions of the Janet basis are
        the components of the generators, in the order of its variables
        (xi along x, eta along y, ...), as for the catalogue.

        A solution is determined by the values of the parametric
        derivatives at a regular point z0; X_k is the one where the k-th of
        them (parametric_derivatives()) is 1 and the others 0. Every
        derivative of a solution at z0 is then a linear combination of
        these values (its normal form modulo the Janet basis), and so are
        the derivatives of [X_i, X_j], a solution as well: c_ij^k is its k-th
        parametric derivative at z0. The basis depends on z0 (point, by
        default the first regular point with small integer coordinates),
        the algebra up to isomorphism does not.

        The Killing vectors of the plane (xi_x = eta_y = xi_y + eta_x = 0):
        translations and the rotation, the Euclidean algebra e(2).
        symmetry_algebra (delierium.classification) does this for the
        determining equations of a differential equation.

        >>> from sympy import Function, diff
        >>> from delierium.janet_basis import JanetBasis
        >>> x, y = Symbol("x"), Symbol("y")
        >>> xi, eta = Function("xi")(x, y), Function("eta")(x, y)
        >>> killing = [diff(xi, x), diff(eta, y), diff(xi, y) + diff(eta, x)]
        >>> e2 = LieAlgebra.from_janet_basis(JanetBasis(killing, [xi, eta], [x, y]))
        >>> e2.dimension, e2.derived_series(), e2.is_nilpotent()
        (3, [3, 2, 0], False)
        """
        functions, coordinates = list(janet.context.dependent), list(janet.context.independent)
        if len(functions) != len(coordinates):
            raise ValueError("one unknown function (generator component) per variable")
        parametric = janet.parametric_derivatives()
        if parametric is None:
            raise ValueError("infinitely many parametric derivatives: no finite Lie algebra")
        if not parametric:
            return cls.from_structure_constants([])
        keys = [_derivative_key(p, functions, coordinates) for p in parametric]
        top = max((sum(alpha) for _, alpha in keys), default=0) + 1
        indices = [
            alpha for alpha in product(range(top + 1), repeat=len(coordinates)) if sum(alpha) <= top
        ]
        normal_forms = _normal_forms(janet, keys, indices)
        jets = _jets_at_point(normal_forms, coordinates, janet.assumed_nonzero(), point)
        r, n = len(parametric), len(coordinates)

        def bracket_value(i: int, j: int, a: int, beta: tuple[int, ...]) -> Expr:
            """d^beta [X_i, X_j]^a at z0 (Leibniz' rule)."""
            total = sympify(0)
            for b in range(n):
                e_b = tuple(int(m == b) for m in range(n))
                for gamma in product(*(range(m + 1) for m in beta)):
                    rest = tuple(bm - gm + em for bm, gm, em in zip(beta, gamma, e_b, strict=True))
                    weight = prod(binomial(bm, gm) for bm, gm in zip(beta, gamma, strict=True))
                    total += weight * (
                        jets[b, gamma][i] * jets[a, rest][j] - jets[b, gamma][j] * jets[a, rest][i]
                    )
            return total

        c: list[list[list[Expr]]] = [[[sympify(0)] * r for _ in range(r)] for _ in range(r)]
        for i in range(r):
            for j in range(i + 1, r):
                for k, (a, beta) in enumerate(keys):
                    value = cancel(bracket_value(i, j, a, beta))
                    c[i][j][k], c[j][i][k] = value, -value
        return cls.from_structure_constants(c)

    @cached_property
    def structure_constants(self) -> list[list[list[Expr]]]:
        """c[i][j][k] with [X_i, X_j] = sum_k c[i][j][k] X_k; NotClosedError
        if a commutator is not a constant linear combination of the
        generators.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.structure_constants
        [[[0, 0], [1, 0]], [[-1, 0], [0, 0]]]
        """
        r = self.dimension
        c: list[list[list[Expr]]] = [[[sympify(0)] * r for _ in range(r)] for _ in range(r)]
        for i in range(r):
            for j in range(i + 1, r):
                coeffs = self._coordinates_of(self.generators[i].commutator(self.generators[j]))
                for k in range(r):
                    c[i][j][k] = coeffs[k]
                    c[j][i][k] = -coeffs[k]
        return c

    def _coordinates_of(self, v: VectorField) -> list[Expr]:
        """The constants a_k with v = sum_k a_k X_k (they may depend on
        parameters, not on the coordinates); NotClosedError if there are none.

        The identity v = sum_k a_k X_k at random points of the coordinates
        determines the a_k (the X_k being independent); the result is
        verified exactly on the vector fields.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff._coordinates_of(VectorField([-1, 0], [x, y]))
        [-1, 0]
        """
        r = self.dimension
        if r == 0 or v.is_zero():
            return [sympify(0)] * r
        for exact in (False, True):
            a = self._solve_at_points(v, exact)
            if a is not None and self._is_combination(v, a):
                return a
        raise NotClosedError(f"{v!r} is not a linear combination of the generators")

    def _solve_at_points(self, v: VectorField, exact: bool) -> list[Expr] | None:
        """a with sum_k a_k X_k(p) = v(p) at random points p, or None.

        Unless exact, sin, cos, exp, ... of the coordinates are written
        rationally in new variables (_rational_at_points), and the
        transcendental numbers left at the points (sin(a*5/3), exp(3*a/2),
        ...) are replaced by new symbols, so that the linear algebra is over
        rational functions (fast); a relation between them that this loses
        can only make a solution fail the exact check.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff._solve_at_points(VectorField([2 * x, 2 * y], [x, y]), exact=True)
        [0, 2]
        """
        r, n = self.dimension, len(self.coordinates)
        coefficients = [
            [
                _exp_form(c)
                for c in (*(g.coefficients[m] for g in self.generators), v.coefficients[m])
            ]
            for m in range(n)
        ]
        variables = list(self.coordinates)
        parameters: dict[Expr, Expr] = {}
        if not exact:
            rational = _RationalAtPoints(self.coordinates)
            coefficients = [[rational(c) for c in row] for row in coefficients]
            variables += sorted(rational.symbols.values(), key=str)
            # sqrt(f), exp(a), ... of the parameters alone are parts of the a_k
            # ([X_1, X_3] = 2 sqrt(f) X_3): symbols, not random numbers below
            coefficients, parameters = _parameter_symbols(coefficients, variables)
        values = _values_at_points(coefficients, variables, r + 2)
        if values is None:
            return None
        rows = [row[:-1] for row in values]
        rhs = [row[-1] for row in values]
        A = Matrix(rows).row_join(Matrix(rhs))
        # exp(c q) for rational c (exp(3 a/2), exp(12 a/35) at the points) as powers of one
        # t = exp(q/L): a small domain instead of one symbol per number, whose gcds can
        # exceed GMP's limits and abort the process (LIEPDE's generators of Kamke 6.93)
        A, back = _exponentials_as_powers(A)
        if not exact:
            transcendental = {
                e: Dummy()
                for e in A.atoms(Function, Pow)
                if isinstance(e, Function) or not e.exp.is_Integer
            }
            A = A.xreplace(transcendental)
            # the a_k do not depend on the points, so the identity holds for every value
            # of these numbers: random rationals keep the domain small (the result is
            # verified exactly); polynomials of high degree in them made rref slow
            rng = random.Random(len(back) + len(transcendental))
            numbers = [*back, *transcendental.values()]
            A = A.xreplace({d: Rational(rng.randint(2, 97), rng.randint(2, 97)) for d in numbers})
            back = {}
        try:
            M = DomainMatrix.from_Matrix(A).to_field()
            reduced, pivots = M.rref()
        except Exception:  # pylint: disable=broad-exception-caught  # a domain SymPy cannot build
            return None
        if r in pivots or list(pivots[:r]) != list(range(r)):
            return None  # inconsistent or the generators look dependent
        R = reduced.to_Matrix()
        a = [cancel(R[k, r]) for k in range(r)]
        back.update(parameters)
        return [e.xreplace(back) for e in a]

    def _is_combination(self, v: VectorField, a: Sequence[Expr]) -> bool:
        """Whether v = sum_k a_k X_k exactly.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> v = VectorField([-1, 0], [x, y])
        >>> aff._is_combination(v, [-1, 0]), aff._is_combination(v, [1, 0])
        (True, False)
        """
        return all(
            simplify(
                _exp_form(
                    v.coefficients[m]
                    - sum(a[k] * self.generators[k].coefficients[m] for k in range(self.dimension))
                )
            )
            == 0
            for m in range(len(self.coordinates))
        )

    def commutator_table(self) -> Matrix:
        """[X_i, X_j] in terms of the basis symbols X1, X2, ...

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.commutator_table()
        Matrix([
        [  0, X1],
        [-X1,  0]])
        """
        r, c, X = self.dimension, self.structure_constants, self.basis_symbols
        return Matrix(r, r, lambda i, j: sum((c[i][j][k] * X[k] for k in range(r)), sympify(0)))

    def _span_of_brackets(self, left: Matrix, right: Matrix) -> Matrix:
        """A basis (rows, coordinates in X_1..X_r) of [span(left), span(right)].

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> from sympy import eye
        >>> aff._span_of_brackets(eye(2), eye(2))
        Matrix([[1, 0]])
        """
        r, c = self.dimension, self.structure_constants
        vectors = [
            [sum(u[i] * w[j] * c[i][j][k] for i in range(r) for j in range(r)) for k in range(r)]
            for u in left.tolist()
            for w in right.tolist()
        ]
        return _row_basis(vectors, r)

    def derived_series(self) -> list[int]:
        """Dimensions of g, [g, g], [[g, g], [g, g]], ... until it is stable.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.derived_series()
        [2, 1, 0]
        """
        current = Matrix.eye(self.dimension) if self.dimension else zeros(0, 0)
        dims = [self.dimension]
        while current.rows:
            nxt = self._span_of_brackets(current, current)
            if nxt.rows == current.rows:
                break
            dims.append(nxt.rows)
            current = nxt
        return dims

    def lower_central_series(self) -> list[int]:
        """Dimensions of g, [g, g], [g, [g, g]], ... until it is stable.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.lower_central_series()
        [2, 1]
        """
        g = Matrix.eye(self.dimension) if self.dimension else zeros(0, 0)
        current = g
        dims = [self.dimension]
        while current.rows:
            nxt = self._span_of_brackets(g, current)
            if nxt.rows == current.rows:
                break
            dims.append(nxt.rows)
            current = nxt
        return dims

    def is_abelian(self) -> bool:
        """Whether all commutators vanish.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.is_abelian(), LieAlgebra([[1, 0], [0, 1]], [x, y]).is_abelian()
        (False, True)
        """
        return all(e == 0 for e in self.commutator_table())

    def is_solvable(self) -> bool:
        """Whether the derived series ends in 0.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.is_solvable()
        True
        """
        return self.derived_series()[-1] == 0

    def is_nilpotent(self) -> bool:
        """Whether the lower central series ends in 0.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.is_nilpotent()
        False
        """
        return self.lower_central_series()[-1] == 0

    def center(self) -> Matrix:
        """A basis (rows, in X_1..X_r) of the center: the a with
        sum_i a_i c_ij^k = 0 for all j, k.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.center()
        Matrix(0, 2, [])
        >>> LieAlgebra([[1, 0], [0, 1]], [x, y]).center()
        Matrix([
        [1, 0],
        [0, 1]])
        """
        r, c = self.dimension, self.structure_constants
        conditions = Matrix([[c[i][j][k] for i in range(r)] for j in range(r) for k in range(r)])
        if not r:
            return zeros(0, 0)
        null = (
            conditions.nullspace() if conditions.rows else [Matrix.eye(r)[:, i] for i in range(r)]
        )
        return Matrix([list(v) for v in null]) if null else zeros(0, r)

    def killing_form(self) -> Matrix:
        """K_ij = trace(ad X_i ad X_j), (ad X_i)_kj = c_ij^k.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.killing_form()
        Matrix([
        [0, 0],
        [0, 1]])
        """
        r, c = self.dimension, self.structure_constants
        ad = [Matrix(r, r, lambda k, j, i=i: c[i][j][k]) for i in range(r)]
        return Matrix(r, r, lambda i, j: cancel((ad[i] * ad[j]).trace()))

    def type(self) -> "LieAlgebraType | None":
        """The type in Lie's classification of the complex Lie algebras of
        dimension at most 4, with Schwarz's names (section 3.4), None above
        (delierium.lie_algebra_types).

        >>> x, y = Symbol("x"), Symbol("y")
        >>> print(LieAlgebra([[1, 0], [0, 1], [y, -x]], [x, y]).type())  # e(2)
        l3,2(c = -1)
        >>> print(LieAlgebra([[1, 0], [0, 1], [0, y]], [x, y]).type())
        l3,4
        """
        from delierium.lie_algebra_types import (  # pylint: disable=import-outside-toplevel
            lie_algebra_type,
        )

        return lie_algebra_type(self)

    def optimal_system(self) -> "OptimalSystem":
        """A one-dimensional optimal system (experimental, #44,
        delierium.optimal_systems): one generator of every class under the
        adjoint action. The Euclidean algebra e(2): rotations and
        translations.

        >>> x, y = Symbol("x"), Symbol("y")
        >>> LieAlgebra([[1, 0], [0, 1], [-y, x]], [x, y]).optimal_system().representatives
        [X2, X3]
        """
        from delierium.optimal_systems import (  # pylint: disable=import-outside-toplevel
            optimal_system,
        )

        return optimal_system(self)

    def is_semisimple(self) -> bool:
        """Cartan's criterion: the Killing form is nondegenerate.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> aff = LieAlgebra([[1, 0], [x, y]], [x, y])  # d/dx, x d/dx + y d/dy
        >>> aff.is_semisimple()
        False
        """
        return self.dimension > 0 and simplify(self.killing_form().det()) != 0


def _derivative_key(
    e: Expr, functions: list[Expr], coordinates: list[Symbol]
) -> tuple[int, tuple[int, ...]]:
    """(index of the function, multi-index over the coordinates) of a
    derivative of one of the functions, or of the function itself.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> f = Function("f")(x, y)
    >>> _derivative_key(f.diff(x, 2, y), [f], [x, y]), _derivative_key(f, [f], [x, y])
    ((0, (2, 1)), (0, (0, 0)))
    """
    if isinstance(e, Derivative):
        counts = dict(e.variable_count)
        return functions.index(e.expr), tuple(int(counts.get(z, 0)) for z in coordinates)
    return functions.index(e), (0,) * len(coordinates)


def _normal_forms(
    janet: "JanetBasis", keys: list[tuple[int, tuple[int, ...]]], indices: list[tuple[int, ...]]
) -> dict[tuple[int, tuple[int, ...]], list[Expr]]:
    """For each unknown function a and multi-index alpha in indices: the
    coefficients of the normal form of d^alpha f_a modulo janet in the
    parametric derivatives (whose keys are keys).

    >>> from sympy import Function, symbols
    >>> from delierium import JanetBasis
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
    >>> forms = _normal_forms(janet, [(0, (0, 0))], [(0, 0), (1, 0), (2, 0)])
    >>> forms
    {(0, (0, 0)): [1], (0, (1, 0)): [x], (0, (2, 0)): [x**2 + 1]}
    """
    functions, coordinates = list(janet.context.dependent), list(janet.context.independent)
    t = [Dummy(f"t{k}") for k in range(len(keys))]
    result = {}
    for a, f in enumerate(functions):
        for alpha in indices:
            orders = [(z, n) for z, n in zip(coordinates, alpha, strict=True) if n]
            remainder = janet.representation(f.diff(*orders) if orders else f)[1]
            # the parametric derivatives; derivatives of given functions (g'(x) for
            # g(x) y'' + ...) are coefficients
            atoms = {d for d in remainder.atoms(Derivative) if d.expr in functions}
            atoms |= remainder.atoms(AppliedUndef) & set(functions)
            linear = remainder.xreplace(
                {e: t[keys.index(_derivative_key(e, functions, coordinates))] for e in atoms}
            )
            result[a, alpha] = [linear.diff(tk) for tk in t]
    return result


def _jets_at_point(
    normal_forms: dict[tuple[int, tuple[int, ...]], list[Expr]],
    coordinates: list[Symbol],
    assumed_nonzero: list[Expr],
    point: Sequence[Any] | None,
) -> dict[tuple[int, tuple[int, ...]], list[Expr]]:
    """normal_forms at point, or else at the first point with small
    coordinates (integers first, then fractions: sin(4*pi*x) vanishes at
    every integer x) where they are finite and the factors the Janet basis
    assumes nonzero do not vanish.

    >>> from sympy import Function, symbols
    >>> from delierium import JanetBasis
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
    >>> forms = _normal_forms(janet, [(0, (0, 0))], [(0, 0), (1, 0), (2, 0)])
    >>> _jets_at_point(forms, [x, y], [], None)
    {(0, (0, 0)): [1], (0, (1, 0)): [0], (0, (2, 0)): [1]}
    >>> _jets_at_point(forms, [x, y], [x], None)
    {(0, (0, 0)): [1], (0, (1, 0)): [1], (0, (2, 0)): [2]}
    """
    if point is not None:
        candidates: Iterable[tuple[Any, ...]] = [tuple(point)]
    else:
        candidates = _small_points(len(coordinates))
    # vanishing at a singular point: the denominators and the assumptions
    singular = {denom(together(c)) for row in normal_forms.values() for c in row}
    singular_list = sorted(
        {f for f in singular | set(assumed_nonzero) if not f.is_number}, key=count_ops
    )  # the small ones first: they usually reject a point
    for candidate in candidates:
        at = dict(zip(coordinates, map(sympify, candidate), strict=True))
        if any(_vanishes_or_pole(f, at) for f in singular_list):
            continue
        jets = {key: [cancel(c.subs(at)) for c in row] for key, row in normal_forms.items()}
        if not any(c.has(zoo, nan, oo) for row in jets.values() for c in row):
            return jets
    raise ValueError(
        f"{tuple(point)} is not a regular point" if point is not None else "no regular point found"
    )


_SMALL_VALUES: list[Any] = [0, 1, -1, 2, -2, Rational(1, 3), Rational(-1, 3), Rational(3, 7)]


def _small_points(n: int) -> Iterator[tuple[Any, ...]]:
    """The points of _SMALL_VALUES**n, fewest fractions first, then smallest
    sum of absolute values, else in the order of product; lazily: 8**n points
    do not fit in memory for n = 9 (3D gas dynamics).

    >>> points = _small_points(2)
    >>> [next(points) for _ in range(6)]
    [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 2)]
    >>> len(list(_small_points(3))) == 8**3
    True
    """
    fractions = [v for v in _SMALL_VALUES if not isinstance(v, int)]

    @cache
    def sums(f: int, r: int) -> frozenset[Any]:
        """The sums of absolute values of r coordinates, f of them fractions."""
        parts = {sum(c) for c in combinations_with_replacement([abs(v) for v in fractions], f)}
        return frozenset(i + q for i in range(2 * (r - f) + 1) for q in parts)

    def points(r: int, f: int, total: Any) -> Iterator[tuple[Any, ...]]:
        """The tuples of r values with f fractions and absolute sum total."""
        if r == 0:
            if f == 0 and total == 0:
                yield ()
            return
        for v in _SMALL_VALUES:
            g = f - (not isinstance(v, int))
            rest = total - abs(v)
            if 0 <= g <= r - 1 and rest in sums(g, r - 1):
                for tail in points(r - 1, g, rest):
                    yield (v, *tail)

    for f in range(n + 1):
        for total in sorted(sums(f, n)):
            yield from points(n, f, total)


def _vanishes_or_pole(f: Expr, at: dict[Symbol, Expr]) -> bool:
    """Whether f vanishes or has a pole at the point.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> (
    ...     _vanishes_or_pole(1 / x, {x: 0}),
    ...     _vanishes_or_pole(x, {x: 0}),
    ...     _vanishes_or_pole(x - 1, {x: 2}),
    ... )
    (True, True, False)
    """
    value = f.subs(at)
    if value.has(zoo, nan, oo):
        return True
    if not value.is_number:
        # the values of arbitrary functions (f(2), Subs(f'(y), y, 2)) and
        # parameters at random rationals: a finite nonzero value proves that
        # value is no zero (cancel of large values: EqWorld ODE 3.17, 38 s)
        opaque = value.atoms(Subs, AppliedUndef, Derivative) | value.free_symbols
        rng = random.Random(len(opaque))
        sample = value.xreplace(
            {a: Rational(rng.randint(2, 97), rng.randint(2, 97)) for a in opaque}
        )
        if sample.is_number and sample.is_finite and sample != 0:
            return False
        value = cancel(value)
    return value == 0 or value.has(zoo, nan, oo)


def _row_basis(vectors: list[list[Expr]], r: int) -> Matrix:
    """A basis of the span of the vectors (rows in reduced echelon form).

    >>> _row_basis([[1, 2], [2, 4], [0, 1]], 2), _row_basis([], 2)
    (Matrix([
    [1, 0],
    [0, 1]]), Matrix(0, 2, []))
    """
    if not vectors:
        return zeros(0, r)
    reduced, pivots = Matrix(vectors).rref(simplify=True)
    return reduced[: len(pivots), :]


def _exp_form(e: Expr) -> Expr:
    """e with cosh, sinh, tanh, ... written by exp: cosh(b x) is then seen as a
    combination of exp(b x) and exp(-b x) (#202).

    >>> from sympy import cosh, symbols
    >>> x = symbols("x")
    >>> _exp_form(cosh(x))
    exp(x)/2 + exp(-x)/2
    """
    return e.rewrite(exp_) if e.has(HyperbolicFunction) else e


def _exponentials_as_powers(A: Matrix) -> tuple[Matrix, dict[Expr, Expr]]:
    """A with exp(c q), c rational, as t**(c L), t = exp(q/L) a new symbol per q, and
    the substitution back (exact).

    >>> from sympy import Matrix, Rational, exp, symbols
    >>> a = symbols("a")
    >>> B, back = _exponentials_as_powers(Matrix([[exp(3 * a / 2), exp(a / 3)]]))
    >>> len(B.free_symbols - {a}), B.xreplace(back) == Matrix([[exp(3 * a / 2), exp(a / 3)]])
    (1, True)
    """
    # one normal form for the products of exponentials: exp(e2 t (1 - m - n)) and
    # exp(e2 t) exp(-e2 m t) exp(-e2 n t) (SymPy merges products of exp) are the same number,
    # and with the atoms replaced the relation would be lost (AIMS 2026 I-(4))
    A = A.applyfunc(
        lambda c: expand_power_exp(
            c.replace(lambda f: isinstance(f, exp_), lambda f: exp_(expand(f.args[0])))
        )
    )
    groups: dict[Expr, list[tuple[Rational, Expr]]] = {}
    for e in A.atoms(exp_):
        c, q = e.args[0].as_coeff_Mul(rational=True)
        groups.setdefault(q, []).append((c, e))
    replacement: dict[Expr, Expr] = {}
    back: dict[Expr, Expr] = {}
    for q, members in groups.items():
        if len(members) < 2:
            continue
        L = ilcm(1, 1, *[c.q for c, _ in members])
        t = Dummy()
        back[t] = exp_(q / L)
        replacement |= {e: t ** int(c * L) for c, e in members}
    return A.xreplace(replacement), back


def _values_at_points(
    coefficients: list[list[Expr]], variables: list[Symbol], count: int
) -> list[list[Expr]] | None:
    """The rows of coefficients at count random points of the variables
    (one block of rows per point), or None. Points where a coefficient has
    a pole (y = x for 1/(y - x)) are skipped. The variables are taken at
    perfect L-th powers, L the lcm of the denominators of the rational
    exponents: then u**(-4/3) and the like are rational there, not new
    algebraic numbers.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _values_at_points([[x, 1 / (x - y)]], [x, y], 2)
    [[8/5, 10/11], [9/5, 5/3]]
    """
    rng = random.Random(0)
    exponents = [
        e.exp
        for row in coefficients
        for c in row
        for e in c.atoms(Pow)
        if e.exp.is_Rational and not e.exp.is_Integer
    ]
    power = reduce(ilcm, (e.q for e in exponents), 1)
    values: list[list[Expr]] = []
    points = 0
    for _ in range(20 * count):
        if points == count:
            return values
        point = {z: Rational(rng.randint(2, 9), rng.randint(2, 5)) ** power for z in variables}
        block = [[c.subs(point) for c in row] for row in coefficients]
        if any(e.has(zoo, nan, oo) for row in block for e in row):
            continue
        points += 1
        values += block
    return values if points == count else None
