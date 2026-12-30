"""Integration of a scalar ODE by its point symmetries (#43), reduction of
order by one known generator, and integration by the symmetry class
(lie_solve; both #14).

How it works:

1. Reduction of order by one generator X (Hydon 4.1, Olver 2.5): in
   canonical coordinates (r, s) of X, X = d/ds, and an ODE of order n
   invariant under X is an ODE of order n - 1 for w = ds/dr as a function
   of r. The ODE is solved for its highest derivative, y^(n) = f; w, w',
   ..., w^(n-1) are computed with the total derivative d/dr = D_x / D_x r,
   each w^(k) linear in y^(k+1). Solving them for y', ..., y^(n-1) and
   substituting y^(n) = f gives w^(n-1) as a function of x, y, w, ...,
   w^(n-2), which depends on x and y only through r: r(x, y) = r is solved
   for y (or x), locally, with the variables positive.

2. The other symmetries: a generator Y with [X, Y] = lambda X maps the
   invariants of X to invariants of X, so it induces a symmetry of the
   reduced ODE, the prolongation of Y applied to r and w. If X spans a
   one-dimensional ideal of the algebra, all of them do; such an X is a
   common eigenvector of the ad matrices. A solvable algebra over the
   complex numbers always has one (Lie's theorem), over the reals not
   always (the Euclidean algebra e(2)): then only the normalizer of X goes
   down.

3. Integration (Olver, Theorem 2.60; Bluman-Anco 3.4.3): reduce as long as
   there are symmetries. A first order ODE w' = g(r, w) with a symmetry
   (xi, eta) is a quadrature in its canonical coordinates, unless eta = xi g:
   then the solutions are the orbits, an invariant equals a constant. A
   first order ODE without symmetries is left to dsolve's fast methods; an
   ODE of higher order without symmetries ends the integration
   (NotImplementedError). Going back up, a solution of the reduced ODE is
   solved for w = ds/dr, and s(x, y) = int w dr + C is a solution of the ODE
   one order higher: n symmetries of a solvable algebra give the general
   solution of an ODE of order n by n quadratures. Where a solution is not
   solved for w (an integral of an arbitrary function, y'' = f(y')), w or
   the upper limit of the integral becomes the parameter p of a curve
   r(p), w(p), and s = int w r'(p) dp: a ParametricSolution x(p), y(p).

4. Second and third order ODEs by the symmetry class (lie_solve, #14;
   Schwarz, chapter 7, LieSolve), where the generators do not integrate the
   ODE: a group that is not solvable (S^2_8: sl(3), S^2_{3,1}, S^2_{3,2}:
   sl(2), S^3_6), or generators that are not all known. canonical_form (#13)
   gives the class, u = sigma(x, y), v = rho(x, y) and the canonical form
   in v(u); it is solved by integrate_ode with its own symmetries (the
   canonical generators of the class) or else by dsolve, and the solutions
   are taken back by u -> sigma, v -> rho. Only for the classes whose group
   has at least the dimension of the order: S^2_{2,*}, S^2_{3,*}, S^2_8,
   S^3_{3,*}, S^3_{4,*}, S^3_{5,*}, S^3_6, S^3_7.

Which generator to reduce by first: one spanning an ideal, then one with
the largest normalizer; among those one with xi = 0 (x stays the independent
variable), then the simplest. If an integration fails, the next choice is
tried.
"""

import random
import re
from cmath import isfinite
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import count, pairwise
from typing import Any, Literal, overload

from sympy import (
    Add,
    Basic,
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Matrix,
    Piecewise,
    Poly,
    Pow,
    S,
    Symbol,
    Tuple,
    atan,
    cancel,
    degree,
    dsolve,
    exp,
    expand,
    factor,
    fraction,
    integrate,
    log,
    lowergamma,
    ode_order,
    simplify,
    solve,
    sqrt,
    symbols,
    together,
    uppergamma,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import (
    InverseTrigonometricFunction,
    TrigonometricFunction,
)
from sympy.functions.special.bessel import BesselBase
from sympy.functions.special.hyper import TupleParametersBase
from sympy.polys.polyerrors import BasePolynomialError

from delierium.antiderivatives import differentiates_to, root_of_symbolic_power
from delierium.by_derivative import derivative_solution
from delierium.by_linear import (
    linear_in_power,
    schwarzian_form,
    schwarzian_left,
    schwarzian_solution,
)
from delierium.canonical_forms import canonical_form
from delierium.constant_arguments import constant_solution
from delierium.contact_curves import contact_solution
from delierium.first_integrals import cleared, eliminated, first_integrals, named_integrals
from delierium.function_arguments import argument_solution
from delierium.helpers import (
    matching_hints,
    numeric_value,
    numerically_zero,
    plain_symbol,
    random_point,
)
from delierium.hyperexponential import (
    hard_denominator,
    hyperexponential_integral,
    logarithmic_derivative,
    rational_integral,
)
from delierium.invariants import FAST_HINTS, canonical_coordinates
from delierium.kernel_factors import not_linear
from delierium.lie_algebra import LieAlgebra, NotClosedError, VectorField
from delierium.named_functions import Known, with_arbitrary, with_known
from delierium.ode_classes import (
    abel_first_coefficients,
    abel_first_particular,
    abel_first_solution,
    abel_first_to_second,
    abel_second_coefficients,
    abel_second_curves,
    abel_second_solution,
    curve_satisfies,
    emden_fowler_back,
    emden_fowler_image,
    emden_fowler_parameters,
    emden_fowler_path,
    exact_solution,
    first_integral,
    invariant_lines,
    linear_coefficients,
    linear_solution,
    riccati_coefficients,
    riccati_solution,
)
from delierium.order_reductions import Reduction, reductions, solution_back
from delierium.partial_solutions import PartialSolution, integrated, partial_solution
from delierium.reduced_curves import reduced_solution
from delierium.remaining_equations import reduced_once

__all__ = [
    "OrderReduction",
    "ParametricSolution",
    "PartialSolution",
    "back_transform",
    "integrate_ode",
    "lie_solve",
    "reduce_order",
]

type Generator = VectorField | Sequence[Any]


@dataclass(frozen=True, repr=False)
class ParametricSolution:
    """A family of solution curves x = x(p), y = y(p) with the parameter p
    (#43): where a first integral is not solved for the derivative, the
    derivative is the parameter (Kamke, y'' = f(y'): x = C1 + int dp/f(p),
    y = C2 + int p dp/f(p)). x and y are expressions for the independent
    and the dependent variable.

    With a relation (#276) x and y depend on two parameters, p and second,
    and the relation, which holds the constant, connects these: the curve
    where int ds/g(s) - int f(p) dp = C1 is not solved for s.

    >>> from sympy import symbols
    >>> p, q, c = symbols("p q C1")
    >>> ParametricSolution(p, p, p**2)
    ParametricSolution(parameter=p, x=p, y=p**2)
    >>> ParametricSolution(p, p + q, p * q, q, Eq(p - q, c))
    ParametricSolution(parameter=p, x=p + q, y=p*q, second=q, relation=Eq(p - q, C1))
    """

    parameter: Symbol
    x: Expr
    y: Expr
    second: Symbol | None = None
    relation: Eq | None = None

    def __repr__(self) -> str:
        shown = f"parameter={self.parameter!r}, x={self.x!r}, y={self.y!r}"
        if self.relation is not None:
            shown += f", second={self.second!r}, relation={self.relation!r}"
        return f"ParametricSolution({shown})"

    @property
    def free_symbols(self) -> set[Basic]:
        """The symbols of x, y and the relation, the parameters among them.

        >>> from sympy import symbols
        >>> p, c = symbols("p C1")
        >>> sorted(ParametricSolution(p, p, c * p).free_symbols, key=str)
        [C1, p]
        """
        found = S(self.x).free_symbols | S(self.y).free_symbols
        return found if self.relation is None else found | self.relation.free_symbols


type Solution = Eq | ParametricSolution

# reductions tried per integration, choices that fail included
_BUDGET = 12
# seconds for the Janet basis of the symmetries of a reduced ODE whose
# inherited symmetries are used up (Hydon 6.2, #43)
_ANEW_TIMEOUT = 10.0
# integrands small enough for all of integrate's methods, and too large
# for any (they may not end)
_SMALL = 30
_LARGE = 80


@dataclass
class _Level:
    """An ODE w_n = rhs(t, w_0, ..., w_{n-1}) in jet symbols, with symmetries
    (xi, eta) in (t, w_0); reduced: obtained by a reduction of order."""

    t: Symbol
    w: list[Symbol]
    rhs: Expr
    generators: list[tuple[Expr, Expr]]
    reduced: bool = False

    @property
    def order(self) -> int:
        """The order n.

        >>> from sympy import symbols
        >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
        >>> _Level(x, [w0, w1, w2], w1, []).order
        2
        """
        return len(self.w) - 1


def _total(f: Expr, t: Symbol, w: Sequence[Symbol]) -> Expr:
    """The total derivative D_t f on the jet symbols w_0, w_1, ...

    >>> from sympy import symbols
    >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
    >>> _total(x * w0 * w1, x, [w0, w1, w2])
    w0*w1 + w0*w2*x + w1**2*x
    """
    f = S(f)
    return f.diff(t) + sum(b * f.diff(a) for a, b in pairwise(w))


def _prolonged(
    generator: tuple[Expr, Expr], t: Symbol, w: Sequence[Symbol], f: Expr, order: int
) -> Expr:
    """The prolongation of the generator up to order applied to f.

    >>> from sympy import symbols
    >>> x, w0, w1 = symbols("x w0 w1")
    >>> _prolonged((x, w0), x, [w0, w1], w1, 1)  # a scaling leaves y' alone
    0
    """
    xi, eta = S(generator[0]), S(generator[1])
    f = S(f)
    result = xi * f.diff(t) + eta * f.diff(w[0])
    for k in range(1, order + 1):
        eta = cancel(_total(eta, t, w) - w[k] * _total(xi, t, w))
        result += eta * f.diff(w[k])
    return result


def _agrees(e: Expr, f: Expr) -> bool:
    """e == f at four random points (positive values).

    >>> from sympy import symbols, sqrt
    >>> x = symbols("x", positive=True)
    >>> _agrees(sqrt(x**2), x), _agrees(x, 2 * x)
    (True, False)
    """
    rng = random.Random(1)
    variables = sorted(e.free_symbols | f.free_symbols, key=str)
    for _ in range(4):
        point = random_point(variables, rng)
        a, b = numeric_value(e, point), numeric_value(f, point)
        if a is None or b is None or not numerically_zero(a - b, abs(a)):
            return False
    return True


def _solve(e: Expr | Eq, z: Basic) -> list[Expr]:
    """The solutions of e = 0 for z by solve. For a polynomial numerator each
    is checked at random points: SymPy 1.14 solves z**3 - a*x*z + x**3 = 0
    wrongly (its preprocessing scales z by x), but not with symbols for the
    coefficients; NotImplementedError if that fails too. Other solutions may
    hold up to a branch (log, roots), which the constants absorb.

    >>> from sympy import symbols
    >>> x, z, a = symbols("x z a")
    >>> _solve(z**2 - x, z)
    [-sqrt(x), sqrt(x)]
    >>> len(_solve(z**3 - a * x * z + x**3, z))
    3
    """
    e = e.lhs - e.rhs if isinstance(e, Eq) else e
    try:
        solutions = solve(e, z)
    # SymPy's _tsolve recurses without end on some fractional powers and
    # compares symbolic exponents (m/2 + 1/2 < m + 1) (#217); flint divides
    # by zero on some polynomials (2.8.3.82)
    except (RecursionError, TypeError, ZeroDivisionError) as error:
        raise NotImplementedError(f"solve failed for {e} = 0") from error
    numerator = cancel(e).as_numer_denom()[0]
    if not numerator.is_polynomial(z) or all(_root(numerator, z, s) for s in solutions):
        return solutions
    coefficients = Poly(numerator, z).all_coeffs()
    k = symbols(f"k0:{len(coefficients)}", cls=Dummy)
    generic = sum(c * z**i for i, c in enumerate(reversed(k)))
    back = dict(zip(k, coefficients, strict=True))
    solutions = [s.xreplace(back) for s in solve(generic, z)]
    if all(_root(numerator, z, s) for s in solutions):
        return solutions
    raise NotImplementedError(f"solve failed for {e} = 0")


def _root(polynomial: Expr, z: Basic, value: Expr) -> bool:
    """Whether value is a root of the polynomial in z, at random points.

    >>> from sympy import symbols
    >>> x, z = symbols("x z")
    >>> _root(z**2 - x**2, z, x), _root(z**2 - x**2, z, 2 * x)
    (True, False)
    """
    rng = random.Random(4)
    variables = sorted(polynomial.free_symbols - {z}, key=str)
    terms = Add.make_args(polynomial.expand().subs(z, value))
    for _ in range(3):
        point = random_point(variables, rng)
        values = [v for term in terms if (v := numeric_value(term, point)) is not None]
        if len(values) < len(terms) or not all(isfinite(v) for v in values):
            continue
        if not numerically_zero(sum(values), max(abs(v) for v in values)):
            return False
    return True


def _in_invariant(e: Expr, t: Symbol, w0: Symbol, r: Expr, invariant: Symbol) -> Expr:
    """e(t, w0, ...), constant on the orbits of the generator, as a function
    of the invariant r(t, w0): r = invariant solved for w0 (or t), locally,
    with the variables positive; if t or w0 remain, they are given a value
    where e is checked not to depend on them.

    >>> from sympy import symbols
    >>> x, w0, r = symbols("x w0 r")
    >>> _in_invariant(w0**2 / x**2 + 1, x, w0, w0 / x, r)
    r**2 + 1
    """
    e = cancel(e)
    if not e.has(t, w0):
        return e
    local = {z: Dummy(str(z), positive=True) for z in (t, w0, invariant)}
    back = {v: k for k, v in local.items()}
    e_local, r_local, invariant_local = (z.xreplace(local) for z in (e, r, invariant))
    coordinates = {local[t], local[w0]}
    for z in (local[w0], local[t]):
        if not r_local.has(z):
            continue
        best = None
        for solution in _solve(r_local - invariant_local, z):
            g = simplify(e_local.subs(z, solution))
            rest = sorted(g.free_symbols & coordinates, key=str)
            if rest:
                for value in (1, 2, 3, S(1) / 2, 5):
                    h = simplify(g.subs(rest[0], value))
                    if h.is_finite is not False and not h.has(*coordinates) and _agrees(g, h):
                        g = h
                        break
                else:
                    continue
            if best is None or g.count_ops() < best.count_ops():
                best = g
        if best is not None:
            return best.xreplace(back)
    raise NotImplementedError(f"{e} not written as a function of {r}")


def _reduce(
    level: _Level, generator: tuple[Expr, Expr], others: Sequence[tuple[Expr, Expr]]
) -> tuple[_Level, Expr, Expr]:
    """The level reduced by the generator, with the others induced, and the
    canonical coordinates r, s (new variable r, w_0 = ds/dr).

    y'' = y'**2 / y by y d/dy: (log y)'' = 0, the translation of x stays:

    >>> from sympy import symbols
    >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
    >>> new, r, s = _reduce(_Level(x, [w0, w1, w2], w1**2 / w0, []), (0, w0), [(1, 0)])
    >>> r, s, new.rhs, new.generators
    (x, log(w0), 0, [(1, 0)])
    """
    t, w, n = level.t, level.w, level.order
    (r,), s = canonical_coordinates(generator, [t, w[0]])
    new_t = Dummy("r")
    v = list(symbols(f"w0:{n}", cls=Dummy))
    dr = _total(r, t, w)
    # w_j in the jet of y, and y^(j+1) in terms of w_j
    derivatives = [cancel(_total(s, t, w) / dr)]
    for _ in range(1, n):
        derivatives.append(cancel(_total(derivatives[-1], t, w) / dr))
    solved: dict[Symbol, Expr] = {}
    for j in range(n - 1):
        solutions = _solve(derivatives[j].subs(solved) - v[j], w[j + 1])
        if not solutions:
            raise NotImplementedError(f"{derivatives[j]} not solved for {w[j + 1]}")
        solved[w[j + 1]] = solutions[0]
    highest = derivatives[-1].subs(w[n], level.rhs).subs(solved)
    rhs = simplify(_in_invariant(highest, t, w[0], r, new_t))
    induced = []
    if n > 1:
        for other in others:
            a = _in_invariant(_prolonged(other, t, w, r, 0), t, w[0], r, new_t)
            b = _prolonged(other, t, w, derivatives[0], 1).subs(w[1], solved[w[1]])
            b = _in_invariant(simplify(b), t, w[0], r, new_t)
            induced.append((simplify(a), simplify(b)))
    return _Level(new_t, v, rhs, _independent(induced, new_t, v[0]), reduced=True), r, s


def _independent(
    generators: Sequence[tuple[Expr, Expr]], t: Symbol, w0: Symbol
) -> list[tuple[Expr, Expr]]:
    """The generators without those that are linear combinations (over
    the numbers) of the ones before, checked at random points.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _independent([(1, 0), (0, 0), (2, 0), (x, y)], x, y)
    [(1, 0), (x, y)]
    """
    rng = random.Random(2)
    points = [random_point([t, w0], rng) for _ in range(6)]
    chosen: list[tuple[Expr, Expr]] = []
    rows: list[list[Expr]] = []
    for g in generators:
        # subs, not xreplace: a number for the variable of a derivative (psi'(x))
        row = [S(c).subs(p) for p in points for c in g]
        if _rank(Matrix([*rows, row])) > len(rows):
            chosen.append(g)
            rows.append(row)
    return chosen


def _rank(m: Matrix) -> int:
    """The rank of m, with simplify; without where that fails (nan at a
    point, integers too large to print), 0 where both fail: the generator
    is then left out, which loses a solution but gives no wrong one.

    >>> _rank(Matrix([[1, 2], [2, 4]]))
    1
    """
    for simplified in (True, False):
        try:
            return m.rank(simplify=simplified)
        except (TypeError, ValueError):
            continue
    return 0


def _common_eigenvectors(matrices: Sequence[Matrix], n: int) -> list[Matrix]:
    """Bases (columns) of the spaces of the vectors a with a^T M = lambda_M a^T
    for every matrix M, lambda_M real.

    >>> from sympy import Matrix
    >>> _common_eigenvectors([Matrix([[0, 0], [1, 0]]), Matrix([[-1, 0], [0, 0]])], 2)
    [Matrix([
    [1],
    [0]])]
    """
    spaces = [Matrix.eye(n)]
    for m in matrices:
        new = []
        for value, _, vectors in m.T.eigenvects():
            if value.is_real is False:
                continue
            eigenspace = Matrix.hstack(*vectors)
            for space in spaces:
                null = Matrix.hstack(space, -eigenspace).nullspace()
                columns = (
                    Matrix.hstack(*[space * u[: space.cols, :] for u in null]).columnspace()
                    if null
                    else []
                )
                if columns:
                    new.append(Matrix.hstack(*columns))
        spaces = new
        if not spaces:
            break
    return spaces


def _choices(
    generators: Sequence[tuple[Expr, Expr]], t: Symbol, w0: Symbol
) -> list[tuple[tuple[Expr, Expr], list[tuple[Expr, Expr]]]]:
    """(X, the generators inducing symmetries of the ODE reduced by X), best
    first (see the module docstring).

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _choices([(x, y), (1, 0)], x, y)[0]
    ((1, 0), [(x, y)])
    """
    n = len(generators)
    candidates: list[tuple[tuple[Expr, Expr], list[tuple[Expr, Expr]]]] = []
    try:
        c = LieAlgebra([list(g) for g in generators], [t, w0]).structure_constants
    except NotClosedError:
        c = None
    if c is not None:
        # X spanning a common eigenvector of all ad X_j: [X_j, X] is a multiple
        # of X, so every generator induces a symmetry of the reduced ODE
        ads = [Matrix(n, n, lambda i, k, j=j: c[j][i][k]) for j in range(n)]
        for space in _common_eigenvectors(ads, n):
            for col in range(space.cols):
                a = space[:, col]
                X = (
                    simplify(sum(a[i] * S(generators[i][0]) for i in range(n))),
                    simplify(sum(a[i] * S(generators[i][1]) for i in range(n))),
                )
                candidates.append((X, _complement(a, generators)))
    if not candidates:
        # no common eigenvector (or no algebra): each generator X_i with those
        # X_j that normalize it, [X_i, X_j] a multiple of X_i
        for i, X in enumerate(generators):
            normalizer = [
                g
                for j, g in enumerate(generators)
                if j != i and c is not None and all(c[i][j][k] == 0 for k in range(n) if k != i)
            ]
            candidates.append((X, normalizer))
    # most induced symmetries first, then X without a component along t
    # (no new independent variable), then the simplest
    return sorted(
        candidates,
        key=lambda cand: (
            -len(cand[1]),
            S(cand[0][0]) != 0,
            sum(S(e).count_ops() for e in cand[0]),
        ),
    )


def _complement(a: Matrix, generators: Sequence[tuple[Expr, Expr]]) -> list[tuple[Expr, Expr]]:
    """Generators that extend a to a basis.

    >>> from sympy import Matrix, symbols
    >>> x, y = symbols("x y")
    >>> _complement(Matrix([1, 1]), [(1, 0), (0, 1)])
    [(1, 0)]
    """
    n = len(generators)
    rows = [list(a)]
    chosen = []
    for i, g in enumerate(generators):
        unit = [int(i == j) for j in range(n)]
        if Matrix([*rows, unit]).rank() > len(rows):
            rows.append(unit)
            chosen.append(g)
    return chosen


class _Integration:
    """The integration of one ODE: constants C1, C2, ... and the budget of
    reductions."""

    def __init__(self, anew: bool = False) -> None:
        """Fresh constants and the full budget; anew: reduced ODEs without
        inherited symmetries are integrated on their own (_anew).

        >>> _Integration().constant()
        C1
        """
        self.constants = count(1)
        self.used: set[Symbol] = set()
        self.budget = _BUDGET
        self.anew = anew

    def constant(self) -> Symbol:
        """The next constant.

        >>> integration = _Integration()
        >>> integration.constant(), integration.constant()
        (C1, C2)
        """
        c = Symbol(f"C{next(self.constants)}")
        self.used.add(c)
        return c

    def solve(self, level: _Level) -> list[Solution]:
        """The general solution of the level, relations between t and w_0
        (or curves t(p), w_0(p)) with order constants.

        >>> from sympy import S, symbols
        >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
        >>> _Integration().solve(_Level(x, [w0, w1, w2], S(0), [(1, 0), (0, 1)]))  # w'' = 0
        [Eq(w0, C1*x + C2)]
        """
        if not level.generators:
            return self._without_symmetries(level)
        error: Exception = NotImplementedError("no reduction left")
        for generator, others in _choices(level.generators, level.t, level.w[0]):
            if self.budget <= 0:
                break
            self.budget -= 1
            try:
                return self._by(level, generator, others)
            except NotImplementedError as e:
                error = e
        raise error

    def _by(self, level: _Level, generator: tuple[Expr, Expr], others: list) -> list[Solution]:
        """The general solution, by reduction by the generator.

        w' = w with the scaling w d/dw:

        >>> from sympy import symbols
        >>> x, w0, w1 = symbols("x w0 w1")
        >>> _Integration()._by(_Level(x, [w0, w1], w0, [(0, w0)]), (0, w0), [])
        [Eq(log(w0), C1 + x)]
        """
        t, w = level.t, level.w
        if level.order == 1 and simplify(S(generator[1]) - S(generator[0]) * level.rhs) == 0:
            # the solutions are the orbits
            (r,), _ = canonical_coordinates(generator, [t, w[0]])
            return [Eq(r, self.constant())]
        reduced, r, s = _reduce(level, generator, others)
        v = reduced.w[0]
        relations = [Eq(v, reduced.rhs)] if level.order == 1 else self.solve(reduced)
        result: list[Solution] = []
        for relation in relations:
            if isinstance(relation, ParametricSolution):
                curves = [relation]
            elif branches := _branches(relation, v):
                for branch in branches:
                    branch = _absorbed(branch, sorted(branch.free_symbols & self.used, key=str))
                    quadrature = _quadrature(branch, reduced.t, r)
                    # a branch with w = 0 or infinite
                    if not quadrature.has(S.ComplexInfinity, S.NaN):
                        result.append(Eq(s, quadrature + self.constant()))
                continue
            elif not (curves := _parametrized(relation, reduced.t, v)):
                raise NotImplementedError(f"{relation} not solved for the derivative")
            for curve in curves:
                result.extend(self._lifted(curve, level, r, s))
        return result

    def _lifted(
        self, curve: ParametricSolution, level: _Level, r: Expr, s: Expr
    ) -> list[ParametricSolution]:
        """A curve r(p), w(p) of the reduced level as curves t(p), w_0(p) of
        the level: s = int w dr = int w r'(p) dp + C, and r(t, w_0) = r(p),
        s(t, w_0) = s(p) solved for t and w_0.

        y'' = 0 by d/dy (r = x, s = y) and the curve x = p, y' = 1:

        >>> from sympy import symbols
        >>> x, w0, w1, w2, p = symbols("x w0 w1 w2 p")
        >>> level = _Level(x, [w0, w1, w2], S(0), [])
        >>> _Integration()._lifted(ParametricSolution(p, p, S(1)), level, x, w0)
        [ParametricSolution(parameter=p, x=p, y=C1 + p)]
        """
        p, t, w0 = curve.parameter, level.t, level.w[0]
        quadrature = _quadrature(cancel(curve.y * curve.x.diff(p)), p, p) + self.constant()
        return _through(ParametricSolution(p, curve.x, quadrature), r, s, t, w0)

    def _without_symmetries(self, level: _Level) -> list[Solution]:
        """A first order ODE by dsolve's fast methods; a reduced ODE (of any
        order) then anew (_anew).

        >>> from sympy import symbols
        >>> x, w0, w1 = symbols("x w0 w1")
        >>> _Integration()._without_symmetries(_Level(x, [w0, w1], x * w0, []))
        [Eq(w0, C1*exp(x**2/2))]
        """
        if level.order > 1:
            if level.reduced and self.anew:
                return self._anew(level)
            raise NotImplementedError(
                f"no symmetries left for an ODE of order {level.order}: {level.rhs}"
            )
        t, w0 = level.t, level.w[0]
        # a fresh name: the ODE may hold an arbitrary function f
        name = _fresh(level.rhs, ["f"])[0]
        f = Function(name)(t)  # pylint: disable=not-callable
        ode = Eq(f.diff(t), level.rhs.subs(w0, f))
        for hint in matching_hints(ode, f, FAST_HINTS):
            try:
                solution = dsolve(ode, f, hint=hint)
            # TypeError: SymPy compares symbolic interval ends (2.6.2.20)
            except (NotImplementedError, ValueError, TypeError):
                continue
            solutions = solution if isinstance(solution, list) else [solution]
            # 1st_exact may "solve" for f with f still on the right (#217)
            if any(e.lhs == f and e.rhs.has(f) for e in solutions):
                continue
            c = self.constant()
            return [
                Eq(e.lhs.subs(f, w0), e.rhs.subs(f, w0)).subs(Symbol("C1"), c) for e in solutions
            ]
        if level.reduced and self.anew:
            return self._anew(level)
        raise NotImplementedError(f"first order ODE without symmetries not solved: {ode}")

    def _anew(self, level: _Level) -> list[Solution]:
        """A reduced ODE without inherited symmetries, on its own (Hydon 6.2:
        it may have symmetries the ODE does not induce, or belong to a class):
        of first order by integrate_ode's first-order strategies (Riccati,
        Abel, integrating factors, inherited symmetries), of higher order by
        integrate_ode, the Janet basis of its symmetries limited to
        _ANEW_TIMEOUT seconds. Its constants are renamed to the next ones of
        this integration.

        w'' = w' / t, left without symmetries:

        >>> from sympy import symbols
        >>> t, w0, w1, w2 = symbols("t w0 w1 w2")
        >>> integration = _Integration(anew=True)
        >>> integration.constant()
        C1
        >>> integration._anew(_Level(t, [w0, w1, w2], w1 / t, [], reduced=True))
        [Eq(w0, C2 + C3*t**2/2)]
        """
        t, w, n = level.t, level.w, level.order
        f = Function(_fresh(level.rhs, ["f"])[0])(t)  # pylint: disable=not-callable
        ode = f.diff(t, n) - level.rhs.xreplace({w[k]: f.diff(t, k) for k in range(n)})
        # pylint: disable-next=import-outside-toplevel  # janet_basis imports symmetries
        from delierium.janet_basis import LimitExceededError

        try:
            solutions = (
                _first_order_by_translation(ode, f, t)
                or _first_order_by_class(ode, f, t)
                or _first_order_by_inherited(ode, f, t)
                if n == 1
                else integrate_ode(ode, f, t, timeout=_ANEW_TIMEOUT)
            )
        except (NotImplementedError, LimitExceededError) as e:
            raise NotImplementedError(
                f"no symmetries left for an ODE of order {n}: {level.rhs}"
            ) from e
        if not solutions:
            raise NotImplementedError(f"first order ODE without symmetries not solved: {ode}")
        old = sorted(_constants(solutions), key=lambda c: int(c.name[1:]))
        new = {c: self.constant() for c in old}
        result: list[Solution] = []
        for s in solutions:
            if isinstance(s, ParametricSolution):
                x, y = S(s.x).xreplace(new), S(s.y).xreplace(new)
                result.append(replace(s, x=x, y=y))
            else:
                result.append(Eq(s.lhs.subs(f, w[0]), s.rhs.subs(f, w[0])).xreplace(new))
        return result


def _branches(relation: Eq, v: Symbol) -> list[Expr]:
    """relation solved for v, [] if solve fails, or without trying where v
    is inside an inverse trigonometric function and a log or exp (a first
    integral of an Abel equation, PZ 3.4.1.4: solve searches for Lambert W
    solutions without end).

    >>> from sympy import atan, log, symbols
    >>> r, v = symbols("r v")
    >>> _branches(Eq(v**2, r), v), _branches(Eq(r, v + log(v) + v**v), v)
    ([-sqrt(r), sqrt(r)], [])
    >>> _branches(Eq(r, log(v + 1) + atan(v)), v)
    []
    """
    if relation.lhs == v and not relation.rhs.has(v):
        return [relation.rhs]
    kinds = {
        type(f) for f in relation.atoms(Function) if f.has(v) and not isinstance(f, AppliedUndef)
    }
    if any(issubclass(k, InverseTrigonometricFunction) for k in kinds) and kinds & {log, exp}:
        return []
    try:
        # v left inside an integral (its limit) is no solution for v
        return [s for s in _solve(relation, v) if not s.has(v)]
    except NotImplementedError:
        return []


def _parametrized(relation: Eq, r: Symbol, v: Symbol) -> list[ParametricSolution]:
    """The curves r(p), v(p) of a relation not solved for v: the parameter
    p is v, or the upper limit phi(r, v) of an integral in it (phi = p
    solved for v); the relation in r and p is solved for r. [] if that
    fails.

    >>> from sympy import log, symbols
    >>> r, v = symbols("r v")
    >>> _parametrized(Eq(r, v + log(v)), r, v)
    [ParametricSolution(parameter=_p, x=_p + log(_p), y=_p)]
    """
    e = relation.lhs - relation.rhs
    p = Dummy("p")
    limits = {b for i in e.atoms(Integral) for _, *bounds in i.limits for b in bounds}
    for phi in [v, *sorted((b for b in limits if b.has(v) and b != v), key=str)]:
        try:
            pairs = (
                [(e.xreplace({v: p}), p)]
                if phi == v
                else [(e.xreplace({phi: p}).subs(v, V), V) for V in _solve(phi - p, v)]
            )
        except NotImplementedError:
            continue
        curves = []
        for f, V in pairs:
            if f.has(v):
                continue
            try:
                ts = _solve(f, r)
            except NotImplementedError:
                continue
            curves += [ParametricSolution(p, T, V.subs(r, T)) for T in ts if not T.has(r)]
        if curves:
            return curves
    return []


def _quadrature(f: Expr, t: Symbol, upper: Expr) -> Expr:
    """int f dt at t = upper; an unevaluated integral if integrate fails.
    Rational functions by integrate, others by its manual and its risch
    method, all its methods only for small integrands, none for large ones
    and none for integrands holding an unevaluated integral, a Bessel or a
    hypergeometric function (they may not end).

    >>> from sympy import symbols
    >>> r, x = symbols("r x")
    >>> _quadrature(1 / r, r, x**2)
    log(x**2)
    """
    local = Dummy(str(t), positive=True)
    g = f.subs(t, local)
    if (F := _direct_integral(g, local)) is not None:
        return F.subs(local, upper)
    for options, integrand in _attempts(g, local):
        try:
            F = _generic(integrate(integrand, local, **options))
        except (NotImplementedError, TypeError, AttributeError, RecursionError):
            # TypeError: integrate compares None with 0 on some integrands (CRC 3, 8.2.2, L3;8 III);
            # AttributeError: a lazy exception message of SymPy (PZ 3.1.2.152);
            # RecursionError: the manual method on tanh (PZ 3.1.4.61)
            continue
        # integrate's manual method may return nan, or a wrong antiderivative
        if F.has(Integral, S.NaN, S.ComplexInfinity):
            continue
        if differentiates_to(F, integrand, local):
            return F.subs(local, upper)
    rho = Dummy("rho")
    return Integral(f.subs(t, rho), (rho, upper))


def _direct_integral(g: Expr, t: Symbol) -> Expr | None:
    """int g dt without integrate: a rational function with a denominator
    where integrate is slow, or a hyperexponential function.

    >>> from sympy import exp, symbols
    >>> t, a = symbols("t a")
    >>> _direct_integral(t**a * (a + 1 + t) * exp(t), t)
    t**(a + 1)*exp(t)
    >>> _direct_integral(exp(t**2), t)
    """
    if g.is_rational_function(t):
        return rational_integral(g, t) if hard_denominator(g, t) else None
    r = logarithmic_derivative(g, t)
    return None if r is None else hyperexponential_integral(g, r, t)


def _attempts(g: Expr, t: Symbol) -> list[tuple[dict[str, bool], Expr]]:
    """The options of integrate to try on g, with the integrand for each."""
    if g.has(Integral, BesselBase, TupleParametersBase):
        # an integral that failed inside: integrate may not end (#218); Bessel and
        # hypergeometric solutions: its parts rule compares with equals at random
        # points and may not end (PZ 3.1.2.86, about one run in seven)
        return []
    if g.is_rational_function(t):
        return [] if hard_denominator(g, t) else [({}, g)]
    r = logarithmic_derivative(g, t)
    if r is not None and (g.count_ops() > _LARGE or hard_denominator(r, t) or g.has(atan)):
        # not elementary (_direct_integral); exp(atan(t)): risch may not end (PZ 2.1.2.170)
        return []
    if (g := simplify(g)).count_ops() > _LARGE or _circular_root_with_exp(g, t):
        return []
    mixed = _mixed_exponent(g, t)
    attempts: list[tuple[dict[str, bool], Expr]] = [({"risch": True}, g)]
    if not mixed:
        attempts.insert(0, ({"manual": True}, g))
    # all methods together may not end for a symbolic power (PZ 3.1.2.144, 2.1.8.65)
    # or an incomplete gamma function (2.1.8.57); manual finds the easy integrals
    symbolic = (
        mixed
        or _symbolic_exponent(g, t)
        or g.has(lowergamma, uppergamma)
        or _transcendental_exponent(g, t)
    )
    if symbolic or g.count_ops() > _SMALL or root_of_symbolic_power(g, t):
        return attempts
    return [*attempts, ({}, g)]


def _symbolic_exponent(g: Expr, t: Symbol) -> bool:
    """Whether g has a power of a function of t with an exponent that is not
    a number.

    >>> from sympy import exp, symbols
    >>> t, a = symbols("t a")
    >>> _symbolic_exponent((a * t + 1) ** a * exp(t), t), _symbolic_exponent(t**3 * exp(a * t), t)
    (True, False)
    """
    return any(p.base.has(t) and p.exp.free_symbols for p in g.atoms(Pow))


def _mixed_exponent(g: Expr, t: Symbol) -> bool:
    """Whether g has an exponent with a product of t and a log or an inverse
    trigonometric function, exp(t asin(t)) or t**(a t): integrate's manual
    method may not end (PZ 2.1.5.15, 2.1.7.8).

    >>> from sympy import asin, exp, log, symbols
    >>> t, a = symbols("t a")
    >>> [_mixed_exponent(e, t) for e in (exp(t * asin(t)), t ** (a * t), exp(a * asin(t)), t**a)]
    [True, True, False, False]
    """
    if any(p.base.has(t) and p.exp.has(t) for p in g.atoms(Pow)):
        return True
    return any(
        term.atoms(log, InverseTrigonometricFunction) and not term.as_independent(t)[1].is_Function
        for e in g.atoms(exp)
        for term in Add.make_args(expand(e.exp))
    )


def _transcendental_exponent(g: Expr, t: Symbol) -> bool:
    """Whether g has an exponential of a log or of an inverse trigonometric
    function, exp(t log(t)) (PZ 2.1.5.15, 2.1.7.1).

    >>> from sympy import asin, exp, log, sin, symbols
    >>> t = symbols("t")
    >>> [_transcendental_exponent(exp(e), t) for e in (t * log(t), asin(t), sin(t), t**2)]
    [True, True, False, False]
    """
    inner = (e.exp.atoms(log, InverseTrigonometricFunction) for e in g.atoms(exp))
    return any(f.has(t) for functions in inner for f in functions)


def _circular_root_with_exp(g: Expr, t: Symbol) -> bool:
    """Whether g has a root of a trigonometric or hyperbolic function and an
    exponential, exp(-a t) (tanh(l t) - 1)**(3/2): integrate may not end
    (PZ 3.1.4.98, 3.1.6.127).

    >>> from sympy import exp, sqrt, symbols, tan
    >>> t, a = symbols("t a")
    >>> [_circular_root_with_exp(e * exp(a * t), t) for e in (sqrt(tan(t)), tan(t), sqrt(t))]
    [True, False, False]
    """
    return any(e.exp.has(t) for e in g.atoms(exp)) and any(
        not p.exp.is_integer
        and any(f.has(t) for f in p.base.atoms(TrigonometricFunction, HyperbolicFunction))
        for p in g.atoms(Pow)
    )


def _absorbed[B: Basic](e: B, constants: Sequence[Symbol]) -> B:
    """e with exp(k C + a) written C**k exp(a) for each constant C that
    occurs only in such exponentials (C for exp(C), another constant).

    >>> from sympy import exp, symbols
    >>> x, c1, c2 = symbols("x C1 C2")
    >>> _absorbed(exp(2 * c1 + x) + c2 * exp(c2), [c1, c2])
    C1**2*exp(x) + C2*exp(C2)
    """
    for c in constants:
        powers = [a for a in e.atoms(exp) if a.has(c)]
        if not powers or e.xreplace({a: Dummy() for a in powers}).has(c):
            continue
        replacement = {}
        for a in powers:
            k = a.args[0].diff(c)
            if not k.is_Rational or a.args[0].diff(c, 2) != 0:
                break
            replacement[a] = c**k * exp(cancel(a.args[0] - k * c))
        else:
            e = e.xreplace(replacement)
    return e


def _generic(e: Expr) -> Expr:
    """e with every Piecewise replaced by its first case that is not an
    equation: integrate puts the special values first (c = 0), dsolve the
    generic case (c != 0).

    >>> from sympy import Eq, Ne, Piecewise, log, symbols
    >>> x, c = symbols("x c")
    >>> _generic(Piecewise((log(x), Eq(c, 0)), (x**c / c, True)))
    x**c/c
    >>> _generic(Piecewise((x / c, Ne(c, 0)), (x, True)))
    x/c
    """

    def case(piecewise: Piecewise) -> Expr:
        for piece in piecewise.args:
            if not piece.cond.atoms(Eq):
                return piece.expr
        return piecewise.args[-1].expr

    return e.replace(lambda a: isinstance(a, Piecewise), case)


def _jets(ode: Expr, y: Expr, x: Symbol) -> tuple[list[Symbol], Expr]:
    """Jet symbols w_0, ..., w_n and the ODE in them.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> w, ode = _jets(y.diff(x, 2) + y, y, x)
    >>> ode == w[0] + w[2]
    True
    """
    order = max((d.derivative_count for d in ode.atoms(Derivative) if d.expr == y), default=0)
    w = list(symbols(f"w0:{order + 1}", cls=Dummy))
    for k in range(order, 0, -1):
        ode = ode.subs(Derivative(y, (x, k)), w[k])
    return w, ode.subs(y, w[0])


def _generators(generators: Sequence[Generator], y: Expr, w0: Symbol) -> list[tuple[Expr, Expr]]:
    """The generators as tuples (xi, eta), the plain symbol of y replaced by
    w0.

    >>> from sympy import Function, symbols
    >>> x, w0 = symbols("x w0")
    >>> y = Function("y")(x)
    >>> _generators([(x, symbols("y"))], y, w0)
    [(x, w0)]
    """
    name = plain_symbol(y)
    result = []
    for g in generators:
        components = g.coefficients if isinstance(g, VectorField) else g
        result.append(tuple(S(c).subs(name, w0) for c in components))
    return result


def _equation(ode: Expr | Eq) -> Expr:
    """ode = 0 as an expression.

    >>> from sympy import Eq, symbols
    >>> x = symbols("x")
    >>> _equation(Eq(x, 1))
    x - 1
    """
    return ode.lhs - ode.rhs if isinstance(ode, Eq) else S(ode)


@dataclass
class OrderReduction:
    """An ODE reduced by one generator X: equation is the ODE of order n - 1
    for function = w(r), solved for its highest derivative; r and s are the
    canonical coordinates of X in the independent and dependent variable
    (X s = 1, w = ds/dr); generators are the symmetries of the reduced ODE
    induced by the other generators given, in the plain symbols of r and
    w."""

    equation: Eq
    function: Expr
    r: Expr
    s: Expr
    generators: list[tuple[Expr, Expr]]


def reduce_order(
    ode: Expr | Eq,
    generator: Generator,
    dependent: Expr,
    independent: Symbol,
    others: Sequence[Generator] = (),
) -> OrderReduction:
    """The ODE (= 0, or an Eq) reduced by a symmetry: an ODE of one order
    less for w = ds/dr in the canonical coordinates (r, s) of the generator.
    Generators among the others whose commutator with it is a multiple of
    it induce symmetries of the reduced ODE.

    y'' = y'**2/y + y'/x (Hydon, Example 4.4 without the parameter) by the
    scaling y d/dy: r = x, w = y'/y, and the scaling of x remains:

    >>> from sympy import Function, symbols
    >>> x, y_ = symbols("x y")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - y.diff(x) ** 2 / y - y.diff(x) / x
    >>> red = reduce_order(ode, (0, y_), y, x, [(x, 0)])
    >>> red.equation, red.r, red.s, red.generators
    (Eq(Derivative(w(r), r), w(r)/r), x, log(y), [(r, -w)])
    """
    expression, w, branches = _solved(ode, dependent, independent)
    (X, *rest) = _generators([generator, *others], dependent, w[0])
    normalizing = [g for g in rest if _normalizes(g, X, independent, w[0])]
    reduced, r, s = _reduce(_Level(independent, w, branches[0], []), X, normalizing)
    r_name, w_name = (Symbol(name) for name in _fresh(expression, ["r", "w"]))
    fun = Function(str(w_name))(r_name)  # pylint: disable=not-callable
    to_function = {v: fun.diff(r_name, k) for k, v in enumerate(reduced.w)}
    to_function[reduced.t] = r_name
    plain = {w[0]: plain_symbol(dependent)}
    induced = {reduced.t: r_name, reduced.w[0]: w_name}
    return OrderReduction(
        Eq(fun.diff(r_name, len(w) - 2), reduced.rhs.xreplace(to_function)),
        fun,
        r.xreplace(plain),
        s.xreplace(plain),
        [(a.xreplace(induced), b.xreplace(induced)) for a, b in reduced.generators],
    )


def _solved(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[Expr, list[Symbol], list[Expr]]:
    """The ODE as an expression, its jet symbols w_0, ..., w_n and the
    solutions for w_n.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _, w, branches = _solved(y.diff(x) ** 2 - y, y, x)
    >>> len(w), len(branches)
    (2, 2)
    """
    expression = _equation(ode)
    w, jets = _jets(expression, dependent, independent)
    if len(w) < 2:
        raise ValueError("not a differential equation")
    slope = jets.diff(w[-1])
    if any(not p.exp.is_integer for p in jets.atoms(Pow)) and slope != 0 and not slope.has(w[-1]):
        # solve may not end on (w0*w1)**(3/2) or w1**n in the coefficients (PZ 3.2.4.5, 10)
        branches = [factor(-jets.subs(w[-1], 0) / slope)]
    else:
        branches = _solve(jets, w[-1])
    if not branches:
        raise NotImplementedError(f"{ode} not solved for its highest derivative")
    return expression, w, branches


def _normalizes(g: tuple[Expr, Expr], X: tuple[Expr, Expr], t: Symbol, w0: Symbol) -> bool:
    """Whether [X, g] is a constant multiple of X.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _normalizes((x, y), (1, 0), x, y), _normalizes((x**2, 0), (1, 0), x, y)
    (True, False)
    """
    bracket = VectorField(list(X), [t, w0]).commutator(VectorField(list(g), [t, w0]))
    ratios = {simplify(b / S(a)) for a, b in zip(X, bracket.coefficients, strict=True) if S(a) != 0}
    zero_outside = all(
        simplify(b) == 0 for a, b in zip(X, bracket.coefficients, strict=True) if S(a) == 0
    )
    return zero_outside and len(ratios) == 1 and not ratios.pop().has(t, w0)


def _fresh(expression: Expr, names: Sequence[str]) -> list[str]:
    """The names, with a number appended where they occur in expression.

    >>> from sympy import symbols
    >>> r = symbols("r")
    >>> _fresh(r + 1, ["r", "w"])
    ['r1', 'w']
    """
    used = {str(s) for s in expression.free_symbols} | {
        f.func.__name__ for f in expression.atoms(Function)
    }
    result = []
    for name in names:
        candidate, k = name, 0
        while candidate in used:
            k += 1
            candidate = f"{name}{k}"
        result.append(candidate)
    return result


@overload
def integrate_ode(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    *,
    timeout: float | None = None,
    partial: Literal[False] = False,
) -> list[Solution]: ...


@overload
def integrate_ode(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    *,
    timeout: float | None = None,
    partial: bool,
) -> list[Solution] | list[PartialSolution]: ...


def integrate_ode(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    *,
    timeout: float | None = None,
    partial: bool = False,
) -> list[Solution] | list[PartialSolution]:
    """The general solution of a scalar ODE (= 0, or an Eq) by its point
    symmetries, as equations between the independent variable and the
    dependent function with constants C1, C2, ... (implicit where solving for
    the function fails, ParametricSolution where a first integral is not
    solved for the derivative). Generators are tuples in the plain symbols of the
    variables, or VectorFields; by default those of lie_symmetries.
    NotImplementedError for a derivative of symbolic order, or if the
    symmetries do not suffice (an ODE of order two or more without symmetries
    remains) or a step fails, and for an ODE of order two or three the
    canonical form of its symmetry class does not help either (lie_solve, #14:
    for groups that are not solvable, or generators not all given).
    timeout limits the Janet basis of the symmetries, in seconds (LimitExceededError).

    y'' = y'**2/y by the translation d/dx and the scaling y d/dy:

    >>> from sympy import Function, exp, symbols
    >>> x, y_ = symbols("x y")
    >>> y = Function("y")(x)
    >>> integrate_ode(y.diff(x, 2) - y.diff(x) ** 2 / y, y, x, [(1, 0), (0, y_)])
    [Eq(y(x), C2*exp(C1*x))]

    A first-order ODE without given generators is tried first with the
    symmetries inherited from its derivative (#158), one with y' in an
    arbitrary function by contact_curves (#276; one branch of the roots, no
    singular solutions):

    >>> f = Function("f")
    >>> integrate_ode(y - x * y.diff(x) - f(y.diff(x)), y, x)
    [Eq(y(x), C1*x + f(C1))]

    >>> integrate_ode(y.diff(x) - y / x - x * exp(y / x), y, x)
    [Eq(y(x), x*log(-1/(-C1 + x)))]

    partial=True (#276), for a linear ODE whose general solution is not found
    or takes too long: a PartialSolution with the solutions known and the
    equation of order two or more that remains, without the search for the
    general solution, or without known solutions the equation integrated once
    by an integrating factor; that search as usual if neither is found or only
    an equation of first order would remain. Not with generators (ValueError).
    For a second-order ODE with arbitrary functions that is not linear and
    not solved: the first-order equation that remains (_remaining). For a
    nonlinear ODE of order three or more that is not solved without symmetries:
    the equation of one order less that remains (_lowered), or the equation in
    y with constants C1, ... that first integrals leave (_integral_chain) if
    these lower the order by more or there is no other.

    >>> f = Function("f")(x)
    >>> (found,) = integrate_ode(y.diff(x, 3) + f * (x * y.diff(x) - y), y, x, partial=True)
    >>> found.solutions
    (x,)
    >>> f, g = Function("f"), Function("g")
    >>> (found,) = integrate_ode(y.diff(x, 2) - f(y) * g(y.diff(x)), y, x, partial=True)
    >>> print(found.equation, found.variable)
    Eq(Derivative(u(s), s), f(s)*g(u(s))/u(s)) Eq(s, y(x))
    """
    if not all(S(d.derivative_count).is_Integer for d in _equation(ode).atoms(Derivative)):
        raise NotImplementedError("a derivative of symbolic order")
    if partial and (known := _partial(ode, dependent, independent, generators)):
        return known
    if partial and (linear := _by_derivative(ode, dependent, independent, True)):
        return (
            _transformed(ode, dependent, independent)
            or _by_lower_order(ode, dependent, independent)
            or linear
        )
    if partial and _with_arbitrary_functions(ode, dependent, independent):
        return (
            _transformed(ode, dependent, independent)
            or _remaining(ode, dependent, independent)
            or _by_symmetries(ode, dependent, independent, None, timeout)
        )
    if partial and ode_order(_equation(ode), dependent) > 2:
        chain = _integral_chain(ode, dependent, independent)
        left = [PartialSolution((), e, None) for e in chain[-1:]]
        # one order less in new variables, more by two or more first integrals
        lowered = left if len(chain) > 1 else _lowered(ode, dependent, independent) or left
        if lowered := lowered or _by_schwarzian(ode, dependent, independent, True):
            return (
                _transformed(ode, dependent, independent, search=False)
                or _by_lower_order(ode, dependent, independent)
                or _by_integrating_factors(ode, dependent, independent, chain)
                or lowered
            )
    return _general_solution(ode, dependent, independent, generators, timeout)


def _general_solution(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    timeout: float | None = None,
) -> list[Solution]:
    """integrate_ode without partial results."""
    if generators is None and (
        first_order := _first_order_not_solved(ode, dependent, independent)
        or _first_order_by_translation(ode, dependent, independent)
        or _first_order_by_class(ode, dependent, independent)
        or _first_order_by_inherited(ode, dependent, independent)
    ):
        return first_order
    if generators is not None:
        return _by_symmetries(ode, dependent, independent, generators, timeout)
    if solved := (
        _transformed(ode, dependent, independent)
        or _by_lower_order(ode, dependent, independent)
        or _by_integrating_factors(ode, dependent, independent)
    ):
        return solved
    if not _rational_powers(ode, dependent, independent):
        # the symmetries of such an ODE often take minutes
        return _by_named_functions(ode, dependent, independent) or _by_symmetries(
            ode, dependent, independent, None, timeout
        )
    try:
        solutions = _by_symmetries(ode, dependent, independent, None, timeout)
    except NotImplementedError:
        if named := _by_named_functions(ode, dependent, independent):
            return named
        raise
    return solutions or _by_named_functions(ode, dependent, independent)


def _reductions(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[Iterator[Reduction], dict[Expr, Expr]]:
    """The reductions of an ODE of order >= 3 by one order (order_reductions)
    and the way back from their positive symbols.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> found, back = _reductions(y.diff(x, 3) - y.diff(x) ** 3, y, x)
    >>> [r.unknown.subs(back) for r in found][0]
    Derivative(y(x), x)
    """
    equation = _equation(ode)
    w, jets = _jets(equation, dependent, independent)
    names = {v: Dummy(v.name, positive=True) for v in (independent, *w)}
    values = (dependent, *(dependent.diff(independent, k) for k in range(1, len(w))))
    back = {names[independent]: independent}
    back |= {names[v]: value for v, value in zip(w, values, strict=True)}
    e = jets.subs(names, simultaneous=True).doit()
    return reductions(e, names[independent], [names[v] for v in w]), back


def _by_lower_order(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 3 that is not linear, reduced by one order
    (order_reductions), where the reduced ODE is solved without a search for
    symmetries, and one quadrature (PZ 3.2-3.5); [] otherwise.

    >>> from sympy import Function, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> _by_lower_order(y.diff(x, 3) - y.diff(x, 2) ** 2 / y.diff(x), y, x)
    [ParametricSolution(parameter=p, x=C1 + C2*log(p), y=C2*p + C3)]
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    found, back = _reductions(ode, dependent, independent)
    x = next(v for v, value in back.items() if value == independent)
    constant = Symbol(_fresh(equation, [f"C{n}"])[0])
    for reduction in found:
        new, v = reduction.new, reduction.new.args[0]
        try:
            solutions = (
                _transformed(reduction.equation, new, v)
                or _by_named_functions(reduction.equation, new, v)
                or _by_lower_order(reduction.equation, new, v)
            )
        except (NotImplementedError, BasePolynomialError):
            continue
        curves = [c for s in solutions for c in _curves(s, new, v)]
        if not curves:
            continue
        result: list[Solution] = []
        for curve in curves:
            p, at_x, at_y = solution_back(reduction, curve, x, constant, _last_quadrature)
            if at_x == p:
                result.append(Eq(dependent, at_y.subs(p, independent)))
            elif reduction.kind == "autonomous" and curve[1] == p:
                result.append(Eq(independent, at_x.subs(p, reduction.variable.subs(back))))
            else:
                name = Symbol(_fresh(Tuple(equation, at_x, at_y), ["p"])[0])
                result.append(ParametricSolution(name, at_x.subs(p, name), at_y.subs(p, name)))
        return result
    return []


def _last_quadrature(f: Expr, t: Symbol) -> Expr:
    """_quadrature, but an unevaluated integral for a root of anything but a
    polynomial of degree <= 2: elementary only by chance, and integrate may
    not end (PZ 3.3.1.2).

    >>> from sympy import symbols
    >>> t, n = symbols("t n", positive=True)
    >>> _last_quadrature(1 / sqrt(t), t), _last_quadrature(1 / sqrt(t**n + 1), t).func
    (2*sqrt(t), <class 'sympy.integrals.integrals.Integral'>)
    """
    roots = [p.base for p in f.atoms(Pow) if p.has(t) and not p.exp.is_integer]
    if all(b.is_polynomial(t) and degree(b, t) <= 2 for b in roots):
        return _quadrature(f, t, t)
    rho = Dummy("rho")
    return Integral(f.subs(t, rho), (rho, t))


def _curves(solution: Solution, y: Expr, x: Symbol) -> list[tuple[Symbol, Expr, Expr]]:
    """_curve, with both roots of a solution y**2 = R(x); the parameter is
    positive.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> [Y.subs(p, x) for p, _, Y in _curves(Eq(y**2, x + 1), y, x)]
    [sqrt(x + 1), -sqrt(x + 1)]
    """
    if isinstance(solution, Eq) and solution.lhs == y**2 and not solution.rhs.has(y):
        solutions: list[Solution] = [Eq(y, sign * sqrt(solution.rhs)) for sign in (1, -1)]
    else:
        solutions = [solution]
    found = []
    for s in solutions:
        if (curve := _curve(s, y, x)) is not None:
            p = Dummy("p", positive=True)
            found.append((p, curve[1].subs(curve[0], p), curve[2].subs(curve[0], p)))
    return found


def _lowered(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[PartialSolution]:
    """The equation of one order less that remains of an ODE of order >= 3
    that is not linear (order_reductions), [] if none is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> (found,) = _lowered(y.diff(x, 3) - f(x * y.diff(x) - y), y, x)
    >>> print(found.equation, found.substitution, sep="\\n")
    Eq(-f(u(x)) + Derivative(u(x), (x, 2))/x - Derivative(u(x), x)/x**2, 0)
    Eq(u(x), x*Derivative(y(x), x) - y(x))
    >>> (found,) = _lowered(y.diff(x, 3) - f(y), y, x)
    >>> print(found.variable, found.substitution)
    Eq(s, y(x)) Eq(u(s), Derivative(y(x), x))
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    found, back = _reductions(ode, dependent, independent)
    reduction = next(found, None)
    if reduction is None:
        return []
    names = _fresh(equation, ["s", "u"])
    same = reduction.kind == "linear"
    s = independent if same else Symbol(names[0])
    v = reduction.new.args[0]
    new = Function(names[1])(s)  # pylint: disable=not-callable
    lower = reduction.equation.subs(reduction.new, new.func(v)).doit().subs(v, s)
    return [
        PartialSolution(
            (),
            Eq(lower, 0),
            Eq(new, reduction.unknown.subs(back)),
            None if same else Eq(s, reduction.variable.subs(back)),
        )
    ]


def _integral_chain(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Eq]:
    """F1(x, y, ..., y^(n-1)) = C1 for an ODE of order n >= 3 that is not
    linear, by an integrating factor (first_integrals), F2(x, y, ..., C1) =
    C2 for this equation or from a second first integral without y^(n-1),
    and so on down to order 1 or as far as there is one.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> first, second, third = (y.diff(x, k) for k in (1, 2, 3))
    >>> _integral_chain(y * third - first * second - f(x) * y**2, y, x)
    [Eq(Integral(-f(_rho), (_rho, x)) + Derivative(y(x), (x, 2))/y(x), C1)]
    >>> len(_integral_chain(y * y.diff(x, 4) - second**2 - f(x), y, x))
    2
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    w, jets = _jets(equation, dependent, independent)
    names = {v: Dummy(v.name, positive=True) for v in (independent, *w)}
    # exp(a x) is positive for a real parameter a
    names |= {v: Dummy(v.name, real=True) for v in jets.free_symbols - set(names)}
    constants = [Symbol(c) for c in _fresh(equation, [f"C{k}" for k in range(1, n)])]
    values = (dependent, *(dependent.diff(independent, k) for k in range(1, len(w))))
    back = {new: old for old, new in names.items()}
    back |= {names[v]: value for v, value in zip(w, values, strict=True)}
    e = jets.subs(names, simultaneous=True).doit()
    x, jet = names[independent], [names[v] for v in w]
    chain: list[Eq] = []
    while len(jet) > 2:
        integrals = [F for _, F in first_integrals(e, x, jet, lambda f, t: _quadrature(f, t, t))]
        if not integrals:
            break
        integrals.sort(key=lambda F: F.count_ops())
        jet = jet[:-1]
        e = cleared(integrals[0] - constants[len(chain)], jet[-1])
        chain.append(Eq(integrals[0].subs(back), constants[len(chain)]))
        if not any(e.diff(v).has(*jet) for v in jet):
            # linear: solved better as a whole (PZ 5.2.6.67)
            break
        if len(jet) > 2:
            lower = (eliminated(e, F, jet) for F in integrals[1:])
            F = next((F for F in lower if F is not None), None)
            if F is not None:
                jet = jet[:-1]
                e = F - constants[len(chain)]
                chain.append(Eq(F.subs(back), constants[len(chain)]))
    return chain


def _by_integrating_factors(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, chain: Sequence[Eq] | None = None
) -> list[Solution]:
    """An ODE of order >= 3 with first integrals (chain = _integral_chain), the
    equation of lowest order that remains solved without a search for
    symmetries, else the one before; [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> first, second, third = (y.diff(x, k) for k in (1, 2, 3))
    >>> _by_integrating_factors(y * third - first * second - y * second, y, x)[0].lhs
    y(x)
    """
    if chain is None:
        chain = _integral_chain(ode, dependent, independent)
    known = _equation(ode).free_symbols
    # the methods for the lower equation have a C1 of their own
    names = _fresh(_equation(ode), [f"K{k}" for k in range(1, len(chain) + 1)])
    neutral = {e.rhs: Symbol(name) for e, name in zip(chain, names, strict=True)}
    for k in range(len(chain), 0, -1):
        lower, integrals = named_integrals(chain[k - 1].xreplace(neutral), dependent, independent)
        try:
            solutions = _directly_solved(lower, dependent, independent)
        except (NotImplementedError, BasePolynomialError):
            continue
        if solutions:
            own = sorted(_constants(solutions) - known, key=lambda c: int(c.name[1:]))
            new = {c: Symbol(f"C{int(c.name[1:]) + k}") for c in own}
            found = solutions
            for G, integral in integrals.items():
                found = [
                    replace(s, x=S(s.x).replace(G, integral), y=S(s.y).replace(G, integral))
                    if isinstance(s, ParametricSolution)
                    else s.replace(G, integral)
                    for s in found
                ]
            # last: the integrals hold constants of the chain, too
            return _renamed(found, new | {name: c for c, name in neutral.items()})
    return []


def _renamed(solutions: Sequence[Solution], names: dict[Symbol, Symbol]) -> list[Solution]:
    """The solutions with other names of their constants.

    >>> from sympy import symbols
    >>> x, C1, C2, K = symbols("x C1 C2 K")
    >>> _renamed([Eq(x, C1 + K)], {C1: C2, K: C1})
    [Eq(x, C1 + C2)]
    """
    return [
        replace(s, x=S(s.x).xreplace(names), y=S(s.y).xreplace(names))
        if isinstance(s, ParametricSolution)
        else s.xreplace(names)
        for s in solutions
    ]


def _directly_solved(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """The solutions by the methods that need no symmetries, [] if none solves it.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _directly_solved(y.diff(x) - y / x, y, x)
    [Eq(-y(x)/x, C1)]
    """
    if ode_order(_equation(ode), dependent) == 1:
        by_translation = _first_order_by_translation(ode, dependent, independent)
        return by_translation or _first_order_by_class(ode, dependent, independent)
    return (
        _transformed(ode, dependent, independent, search=False)
        or _by_named_functions(ode, dependent, independent)
        or _by_lower_order(ode, dependent, independent)
    )


def _rational_powers(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> bool:
    """The ODE consists of powers with rational exponents, those of the
    derivatives integers: no functions like sinh y, no y**n.

    >>> from sympy import Function, exp, sqrt, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> [
    ...     _rational_powers(y.diff(x, 2) - e, y, x)
    ...     for e in (x * sqrt(y), y**n, exp(y), sqrt(y.diff(x)))
    ... ]
    [True, False, False, False]
    """
    equation = _equation(ode)
    w, jets = _jets(equation, dependent, independent)
    names = {independent, *w}
    return not any(
        f.exp.free_symbols or (f.base in w[1:] and not f.exp.is_integer)
        if isinstance(f, Pow)
        else f.free_symbols & names
        for f in jets.atoms(Pow, Function)
        if f.free_symbols & names
    )


def _transformed(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, search: bool = True
) -> list[Solution]:
    """An ODE of order >= 2 by the methods that need no symmetries, [] if none
    of them solves it. search: symmetries for the first integral of an exact ODE.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _transformed(y.diff(x, 2) - y.diff(x), y, x)
    [Eq(y(x), C1 + C2*exp(x))]
    """
    return (
        _constant_arguments(ode, dependent, independent)
        or _linear(ode, dependent, independent)
        or _second_order_by_emden_fowler(ode, dependent, independent)
        or _by_derivative(ode, dependent, independent)
        or _by_square(ode, dependent, independent)
        or _by_power(ode, dependent, independent)
        or _by_schwarzian(ode, dependent, independent)
        or _by_exchange(ode, dependent, independent)
        or _by_first_integral(ode, dependent, independent, search)
        or _by_reduced_curves(ode, dependent, independent)
    )


def _by_symmetries(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None,
    timeout: float | None,
) -> list[Solution]:
    """The general solution by the generators, by default those of
    lie_symmetries (integrate_ode).

    >>> from sympy import Function, symbols
    >>> x, y_ = symbols("x y")
    >>> y = Function("y")(x)
    >>> _by_symmetries(y.diff(x, 2) - y.diff(x) ** 2 / y, y, x, [(1, 0), (0, y_)], None)
    [Eq(y(x), C2*exp(C1*x))]
    """
    symmetries = None
    if ode_order(_equation(ode), dependent) in (2, 3):
        from delierium.symmetries import LieSymmetries  # pylint: disable=import-outside-toplevel

        try:
            symmetries = LieSymmetries(_equation(ode), dependent, independent, timeout=timeout)
        except BasePolynomialError as error:
            # an arbitrary function of x, y and y' together (PZ 2.9.4.86)
            raise NotImplementedError("no determining equations for this ODE") from error
        if generators is None:
            # a group that is not solvable: the generators cannot integrate
            # the ODE (and may take long to find that out), the canonical form can
            if _symmetry_class(symmetries) in _NOT_SOLVABLE and (
                solved := _lie_solved(ode, dependent, symmetries)
            ):
                return solved
            generators = symmetries.generators()
    try:
        return _integrated(ode, dependent, independent, generators, timeout)
    except NotImplementedError:
        if symmetries is None or not (solved := _lie_solved(ode, dependent, symmetries)):
            raise
        return solved


def _first_order_not_solved(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A first-order ODE with y' in an arbitrary function (contact_solution):
    the relation or curve, [] if it is another ODE or not solved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> _first_order_not_solved(x * y.diff(x) + f(y.diff(x)) - y, y, x)
    [Eq(y(x), C1*x + f(C1))]

    With a relation between two parameters where a quadrature is not inverted:

    >>> g = Function("g")
    >>> ode = x - f(y.diff(x)) * g(x * y.diff(x) - y)
    >>> (curve,) = _first_order_not_solved(ode, y, x)
    >>> curve.x, curve.relation.lhs
    (f(p)*g(q), -Integral(f(_rho), (_rho, p)) + Integral(1/g(_rho), (_rho, q)))
    """
    expression = _equation(ode)
    if ode_order(expression, dependent) != 1:
        return []
    w, jets = _jets(expression, dependent, independent)
    (constant,) = symbols(_fresh(expression, ["C1"]))
    found = contact_solution(
        jets, (independent, w[0], w[1]), constant, lambda f, t: _quadrature(f, t, t)
    )
    if found is None:
        return []
    if found.parameter is None:
        return [Eq(found.x.subs(w[0], dependent), found.y.subs(w[0], dependent))]
    p, q = symbols(_fresh(Tuple(found.x, found.y), ["p", "q"]))
    X, Y = (e.subs(found.parameter, p) for e in (found.x, found.y))
    if found.relation is None:
        return [ParametricSolution(p, X, Y)]
    relation = found.relation.subs({found.parameter: p, found.second: q})
    return [ParametricSolution(p, X.subs(found.second, q), Y.subs(found.second, q), q, relation)]


def _constant_arguments(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A second-order ODE with arbitrary functions of arguments that are
    constant on the solutions (constant_solution, PZ 2.9.6): explicit where
    possible; [] if it is another ODE or not solved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f, F = Function("y")(x), Function("f"), Function("F")
    >>> first, second = y.diff(x), y.diff(x, 2)
    >>> _constant_arguments(f(second) + x * second - first, y, x)
    [Eq(y(x), C1 + C2*x**2 + x*f(2*C2))]
    >>> _constant_arguments(F(x * second, x**2 * second - x * first + y), y, x)
    [Eq(F(C2, -C1*x - C2*x*log(x) + y(x)), 0)]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) != 2 or not equation.has(AppliedUndef):
        return []
    w, jets = _jets(equation, dependent, independent)

    def solutions_of(other: Expr, y: Expr) -> list[Eq]:
        try:
            solutions = _general_solution(other, y, independent)
        except NotImplementedError:
            return []
        return [s for s in solutions if isinstance(s, Eq)]

    constants = symbols(_fresh(equation, ["C1", "C2"]))
    found = constant_solution(jets, independent, w, constants, solutions_of)
    if found is None:
        return []
    slope = found.diff(w[0])
    if found.has(w[0]) and not slope.has(w[0]):
        return [Eq(dependent, expand(w[0] - found / slope))]
    return [Eq(found.subs(w[0], dependent), 0)]


def _by_named_functions(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A second-order ODE without arbitrary functions as a special case of one
    with them (named_functions, PZ 2.2-2.8), or by _by_reduced_curves itself;
    [] if it is another ODE or not solved.

    >>> from sympy import Function, log, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> _by_named_functions(y.diff(x, 2) - log(y) ** n * y.diff(x) ** 2, y, x)
    [Eq(x, C1 + C2*Integral(exp(Integral(-log(_rho)**n, (_rho, _rho))), (_rho, y(x))))]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) != 2 or equation.atoms(AppliedUndef) - {dependent}:
        return []
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(branches) != 1:
        return []
    names = tuple(Dummy(v.name, positive=True) for v in (independent, w[0], w[1]))
    first = dependent.diff(independent)
    second = branches[0].subs(dict(zip((independent, w[0], w[1]), names, strict=True)))
    back = dict(zip(names, (independent, dependent, first), strict=True))
    # not the name of the dependent function
    name = "_g" if str(dependent.func).startswith("_f") else "_f"
    for powers in (False, True):
        general, known = with_arbitrary(second, names, powers, name)
        if not known:
            continue
        other = dependent.diff(independent, 2) - general.subs(back)
        if solutions := _transformed(other, dependent, independent):
            return [_with_known(s, known) for s in solutions]
    return _by_reduced_curves(ode, dependent, independent, arbitrary=False)


def _with_known(solution: Solution, known: Known) -> Solution:
    """The solution with the known values of the arbitrary functions.

    >>> from sympy import Function, sinh, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> _with_known(Eq(y, f(x)), {f: (x, sinh(x))})
    Eq(y(x), sinh(x))
    """
    if isinstance(solution, ParametricSolution):
        relation = solution.relation
        return replace(
            solution,
            x=with_known(solution.x, known),
            y=with_known(solution.y, known),
            relation=None if relation is None else _with_known(relation, known),
        )
    return Eq(with_known(solution.lhs, known), with_known(solution.rhs, known))


def _by_reduced_curves(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, arbitrary: bool = True
) -> list[Solution]:
    """A second-order ODE with arbitrary functions by coordinates s(x, y),
    z(x, y, y') with dz/ds = K(s, z) (reduced_solution, PZ 2.9): a relation
    or a curve; [] if it is another ODE or not solved. arbitrary=False: also
    without arbitrary functions.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> _by_reduced_curves(y.diff(x, 2) - f(x * y.diff(x) - y) / x, y, x)[0].y.func
    <class 'sympy.core.mul.Mul'>
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) != 2:
        return []
    if arbitrary and not equation.atoms(AppliedUndef) - {dependent}:
        return []
    w, jets = _jets(equation, dependent, independent)
    first, last = symbols(_fresh(equation, ["C1", "C2"]))
    found = reduced_solution(
        jets, (independent, w[0], w[1], w[2]), (first, last), lambda f, t: _quadrature(f, t, t)
    )
    solutions: list[Solution] = []
    for c in found:
        if c.parameter is None:
            solutions.append(Eq(c.x.subs(w[0], dependent), c.y.subs(w[0], dependent)))
        else:
            p = Symbol(_fresh(Tuple(c.x, c.y), ["p"])[0])
            solutions.append(ParametricSolution(p, *(e.subs(c.parameter, p) for e in (c.x, c.y))))
    return solutions


def _first_order_by_translation(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """A first-order ODE y' = f(y) or y' = f(x) integrated by the translation
    it admits (d/dx or d/dy): [] if it is of higher order or neither. No
    symmetry search: for y' = f(y) with a symbolic exponent that search
    (ansatz, inherited symmetries) does not finish.

    >>> from sympy import Function, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> _first_order_by_translation(y.diff(x) - y**n, y, x)
    [Eq(y(x), ((C1 - x)*(n - 1))**(-1/(n - 1)))]
    >>> _first_order_by_translation(y.diff(x) - x * y, y, x)
    []
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 2:
        return []
    for variable, generator in ((independent, (1, 0)), (w[0], (0, 1))):
        if all(not b.has(variable) for b in branches):
            try:
                return _integrated(ode, dependent, independent, [generator])
            except NotImplementedError:
                return []
    return []


def _first_order_by_class(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, exchange: bool = True
) -> list[Solution]:
    """A first-order ODE of a class solved by a transformation (#218,
    ode_classes): a Riccati equation by a particular solution, an Abel
    equation with a constant (or, second kind, linear) invariant, one with
    arbitrary functions by an argument of these (argument_solution), else by
    an integrating factor (exact_solution), else (exchange) the same for x as
    a function of y or of an invariant line (_by_invariant_line). [] if it is
    of higher order, of no such class, or the transformation fails.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _first_order_by_class(y.diff(x) - y**2 + 2 / x**2, y, x)
    [Eq(y(x), -2/x + 1/(x**4*(C1 + 1/(3*x**3))))]
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 2 or len(branches) != 1:
        return []
    (constant,) = symbols(_fresh(_equation(ode), ["C1"]))
    rhs = branches[0]

    def quadrature(f: Expr, t: Symbol) -> Expr:
        return _quadrature(f, t, t)

    names = (independent, dependent, constant)
    solution = _riccati_or_abel(ode, rhs, w[0], names, quadrature)
    if solution is not None:
        return [solution]
    if (found := argument_solution(rhs, independent, w[0], constant, quadrature)) is not None:
        relation = found.xreplace({w[0]: dependent})
        inside = any(z.limits[0][-1].has(dependent) for z in relation.atoms(Integral))
        return [relation if inside else _explicit(relation, dependent)]
    exact = exact_solution(rhs, independent, w[0], dependent, constant, quadrature)
    if exact is not None:
        return [exact]
    exchanged = _by_invariant_line(rhs, w[0], (independent, dependent)) if exchange else None
    return [] if exchanged is None else [exchanged]


def _by_invariant_line(rhs: Expr, w0: Symbol, names: tuple[Symbol, Expr]) -> Eq | None:
    """w0' = rhs = M/N, M and N polynomials (invariant_lines): x as a
    function of t = L, L = w0 or an invariant line w0 - k x - c, solved by
    _first_order_by_class (without a further exchange), t = L(x, y) put back;
    None if none of them is solved.

    >>> from sympy import Function, symbols
    >>> x, w = symbols("x w")
    >>> y = Function("y")(x)
    >>> _by_invariant_line(1 / (x + w), w, (x, y))
    Eq((-x - y(x) - 1)*exp(-y(x)), C1)
    """
    independent, dependent = names
    M, N = fraction(cancel(rhs))
    lines = invariant_lines(M, N, independent, w0)
    if lines is None:
        return None
    t = Dummy("t")
    X = Function("X")(t)  # pylint: disable=not-callable
    for line in [w0, *lines]:
        w_of_t = t + w0 - line  # line = t solved for w0 (line is w0 - k x - c)
        dt = cancel(rhs.subs(w0, w_of_t) - w_of_t.diff(independent))
        if dt == 0:
            continue
        ode = Eq(X.diff(t), cancel(1 / dt).subs(independent, X))
        for relation in _first_order_by_class(ode, X, t, exchange=False):
            if isinstance(relation, Eq):
                return relation.subs(X, independent).subs(t, line.subs(w0, dependent))
    return None


def _riccati_or_abel(
    ode: Expr | Eq,
    rhs: Expr,
    w0: Symbol,
    names: tuple[Symbol, Expr, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Solution | None:
    """w0' = rhs as a Riccati or Abel equation (see _first_order_by_class);
    None if it is neither or not solved."""
    independent, dependent, constant = names
    if (riccati := riccati_coefficients(rhs, w0)) is not None:
        return riccati_solution(*riccati, independent, dependent, constant, quadrature)
    if (first := abel_first_coefficients(rhs, w0)) is not None:
        solution = abel_first_solution(first, independent, dependent, constant, quadrature)
        if solution is not None:
            return solution
        return _abel_first_by_second(ode, first, names, quadrature)
    if (second := abel_second_coefficients(rhs, w0)) is not None:
        solution = abel_second_solution(second, independent, dependent, constant, quadrature)
        if solution is not None:
            return solution
        return _abel_by_table(ode, second, names, quadrature)
    return None


def _abel_first_by_second(
    ode: Expr | Eq,
    coefficients: tuple[Expr, Expr, Expr, Expr],
    names: tuple[Symbol, Expr, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Solution | None:
    """An Abel equation of the first kind with a particular solution r
    (abel_first_particular): y = r + 1/w gives one of the second kind
    (abel_first_to_second), solved by abel_second_solution or the table;
    None if there is no r or the second kind is not solved."""
    independent, dependent, constant = names
    r = abel_first_particular(coefficients, independent)
    if r is None:
        return None
    second = abel_first_to_second(coefficients, r)
    w = Function("w")(independent)  # pylint: disable=not-callable
    solution = abel_second_solution(second, independent, w, constant, quadrature)
    if solution is not None:
        # the relation in w(x), w = 1/(y - r)
        return solution.subs(w, 1 / (dependent - r))
    for tau, X, W in abel_second_curves(second, independent, constant, quadrature):
        curve = (tau, X, r.subs(independent, X) + 1 / W)
        if curve_satisfies(_equation(ode), curve, independent, dependent, 1):
            return ParametricSolution(*curve)
    return None


def _abel_by_table(
    ode: Expr | Eq,
    coefficients: tuple[Expr, Expr, Expr, Expr],
    names: tuple[Symbol, Expr, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> ParametricSolution | None:
    """An Abel equation of the second kind by the handbook's table of
    canonical forms (abel_second_curves): the first curve that satisfies the
    ODE, None if none does."""
    independent, dependent, constant = names
    for curve in abel_second_curves(coefficients, independent, constant, quadrature):
        if curve_satisfies(_equation(ode), curve, independent, dependent, 1):
            return ParametricSolution(*curve)
    return None


def _linear_form(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[list[Expr], Expr] | None:
    """[a_0 ... a_(n-1)] and R of y^(n) + sum a_k y^(k) = R, n >= 2; None for
    another ODE.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _linear_form(x * y.diff(x, 2) + y - x, y, x)
    ([1/x, 0], 1)
    """
    w, jets = _jets(_equation(ode), dependent, independent)
    slope = jets.diff(w[-1])
    # the time of factor in _solved depends on chance (PZ 2.9.3.19-21 as y**2)
    if slope != 0 and not slope.has(w[-1]) and not_linear(-jets.subs(w[-1], 0) / slope, w[:-1]):
        return None
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return None
    if len(w) < 3 or len(branches) != 1:
        return None
    found = linear_coefficients(branches[0], w[:-1])
    return None if found is None else (list(found[0]), found[1])


def _partial(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
) -> list[PartialSolution]:
    """The PartialSolution of a linear ODE where an equation of order two or
    more remains, by known solutions, else by integrating factors, else []."""
    if generators is not None:
        raise ValueError("partial=True does not use generators")
    form = _linear_form(ode, dependent, independent)
    if form is None:
        return []
    found = partial_solution(*form, independent, dependent, lambda f, t: _quadrature(f, t, t))
    if found is None:
        n = len(form[0])
        constants = symbols(_fresh(_equation(ode), [f"C{k}" for k in range(1, n + 1)]))
        lower = integrated(*form, independent, constants[::-1], lambda f, t: _quadrature(f, t, t))
        if lower is None or len(lower[0]) < 2:
            return []
        b, u = lower
        left = Add(*(e * dependent.diff(independent, k) for k, e in enumerate([*b, S.One])))
        return [PartialSolution((), Eq(left, u), None)]
    if len(form[0]) - len(found.solutions) < 2:
        return []
    return [found]


def _with_arbitrary_functions(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> bool:
    """A second-order ODE with arbitrary functions that is not linear.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> rest = [f(x) * y, f(y), y**2]
    >>> [_with_arbitrary_functions(y.diff(x, 2) - e, y, x) for e in rest]
    [False, True, False]
    """
    equation = _equation(ode)
    return (
        ode_order(equation, dependent) == 2
        and bool(equation.atoms(AppliedUndef) - {dependent})
        and _linear_form(ode, dependent, independent) is None
    )


def _remaining(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[PartialSolution]:
    """The first-order equation that remains of a second-order ODE with
    arbitrary functions (remaining_equations), [] if none is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f, g = Function("y")(x), Function("f"), Function("g")
    >>> first, second = y.diff(x), y.diff(x, 2)
    >>> (found,) = _remaining(second - f(x) * g(first), y, x)
    >>> print(found.equation, found.substitution)
    Eq(Derivative(u(x), x), f(x)*g(u(x))) Eq(u(x), Derivative(y(x), x))
    >>> (found,) = _remaining(second - f(y / x) / x, y, x)
    >>> print(found.equation, found.variable)
    Eq(Derivative(u(s), s), f(s)/(-s + u(s))) Eq(s, y(x)/x)
    """
    equation = _equation(ode)
    w, jets = _jets(equation, dependent, independent)
    names = _fresh(equation, ["s", "u", "C1"])
    s, u, r = Dummy("s"), Dummy("u"), Dummy("r")
    found = reduced_once(
        jets, (independent, w[0], w[1], w[2]), (s, u, r), lambda f, t: _quadrature(f, t, t)
    )
    if found is None:
        return []

    def in_y(e: Expr) -> Expr:
        return e.subs({w[1]: dependent.diff(independent), w[0]: dependent})

    if not isinstance(found, tuple):
        return [PartialSolution((), Eq(in_y(found), Symbol(names[2])), None)]
    at_s, at_u, relation = found
    same = at_s == independent
    v = independent if same else Symbol(names[0])
    new = Function(names[1])(v)  # pylint: disable=not-callable
    rest = (r - relation).expand()
    explicit = not rest.has(r)
    left, right = (r, r - relation) if explicit else (relation, S.Zero)
    back = {u: new, s: v, r: new.diff(v)}
    return [
        PartialSolution(
            (),
            Eq(left.subs(back), right.subs(back)),
            Eq(new, in_y(at_u)),
            None if same else Eq(v, in_y(at_s)),
        )
    ]


def _linear(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A linear ODE of order >= 2 by exponential solutions and reduction of
    order (ode_classes.linear_solution; order 2: a particular solution of its
    Riccati equation, #218); [] if it is no such ODE or none is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _linear(x**2 * y.diff(x, 2) - 2 * x * y.diff(x) + 2 * y, y, x)
    [Eq(y(x), C1*x + C2*x**2)]
    """
    found = _linear_form(ode, dependent, independent)
    if found is None:
        return []
    a, R = found
    n = len(a)
    constants = symbols(_fresh(_equation(ode), [f"C{k}" for k in range(1, n + 1)]))
    try:
        solution = linear_solution(
            a, R, independent, dependent, constants, lambda f, t: _quadrature(f, t, t)
        )
        if solution is None:
            lower = integrated(a, R, independent, constants, lambda f, t: _quadrature(f, t, t))
            if lower is not None and len(lower[0]) == 1:
                solution = linear_solution(
                    *lower,
                    independent,
                    dependent,
                    constants[:1],
                    lambda f, t: _quadrature(f, t, t),
                )
    # simplify's polynomial division may fail on large algebraic numbers (PZ 4.1.2.2)
    except BasePolynomialError:
        return []
    return [] if solution is None else [solution]


def _curve(solution: Solution, y: Expr, x: Symbol) -> tuple[Symbol, Expr, Expr] | None:
    """A solution as a curve (parameter, x, y): y = f(x) with the parameter
    x, x = g(y) with the parameter y; None for other relations.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _, X, Y = _curve(Eq(y, x**2), y, x)
    >>> Y == X**2
    True
    """
    if isinstance(solution, ParametricSolution):
        if solution.relation is not None:
            return None
        return solution.parameter, solution.x, solution.y
    p = Dummy("p")
    lhs, rhs = solution.lhs, solution.rhs
    if lhs == y and not rhs.has(y):
        return p, p, rhs.subs(x, p)
    if lhs == x and not (g := rhs.subs(y, p)).has(x):
        return p, g, p
    return None


def _by_square(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 2 linear in w = y**2 (y y''' + 3 y' y'' = w'''/2,
    PZ 3.4.2.24, 4.2.6.65, #218) by _linear; its solutions w = R as
    y**2 = R. [] if it is of first order, not linear in w or unsolved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_square(y * y.diff(x, 3) + 3 * y.diff(x) * y.diff(x, 2) - 1, y, x)
    [Eq(y(x)**2, C1*x + C2*x**2/2 + C3 + x**3/3)]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 2:
        return []
    w = Function(_fresh(equation, ["w"])[0])(independent)  # pylint: disable=not-callable
    transformed = fraction(together(equation.subs(dependent, sqrt(w)).doit()))[0]
    if transformed.has(sqrt(w)):
        return []
    solutions = _linear(transformed, w, independent)
    return [
        Eq(dependent**2, s.rhs)
        for s in solutions
        if isinstance(s, Eq) and s.lhs == w and not s.rhs.has(w)
    ]


def _by_power(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order n >= 3 linear in w = y**k (by_linear.linear_in_power, PZ
    3.4.3.12: k = m + 1) by _linear, as y**k = R; [] otherwise.

    >>> from sympy import Function, symbols
    >>> x, m = symbols("x m")
    >>> y = Function("y")(x)
    >>> first, second, third = (y.diff(x, k) for k in (1, 2, 3))
    >>> left = y**2 * third + 3 * m * y * first * second + m * (m - 1) * first**3
    >>> _by_power(left - y ** (2 - m), y, x)
    [Eq(y(x)**(m + 1), C1*x + C2*x**2/2 + C3 + x**3*(m/6 + 1/6))]
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 3:
        return []
    v, e = _jets(equation, dependent, independent)
    if (found := linear_in_power(e, v, independent)) is None:
        return []
    k, a, rest = found
    W = Function(_fresh(equation, ["w"])[0])(independent)  # pylint: disable=not-callable
    linear = Add(*(c * W.diff(independent, j) for j, c in enumerate(a)), rest)
    return [
        Eq(dependent**k, s.rhs)
        for s in _linear(linear, W, independent)
        if isinstance(s, Eq) and s.lhs == W and not s.rhs.has(W)
    ]


def _by_derivative(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, partial: bool = False
) -> list[Any]:
    """An ODE of second degree whose derivative is linear (by_derivative, PZ 2.8.1.64,
    3.5.4.5); partial: the linear ODE. [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_derivative(2 * y * y.diff(x, 2) - y.diff(x) ** 2 + 4, y, x)
    [Eq(y(x), C1 + C2*x + x**2*(C2 - 2)*(C2 + 2)/(4*C1))]
    """
    equation = _equation(ode)
    w, e = _jets(equation, dependent, independent)
    constants = symbols(_fresh(equation, [f"C{k}" for k in range(1, len(w) + 1)]))
    found = derivative_solution(e, w, independent, dependent, constants, _linear)
    if found is None:
        return []
    if partial:
        return [PartialSolution((), Eq(found[0], 0), None)]
    return [] if found[1] is None else [Eq(dependent, found[1])]


def _by_schwarzian(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, partial: bool = False
) -> list[Any]:
    """2 y' y''' - 3 y''**2 = f(x) y'**2 + g(y) y'**4 and the like
    (by_linear, PZ 3.5.4.7-9) by linear ODEs; partial: these ODEs. [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> left = 2 * y.diff(x) * y.diff(x, 3) - 3 * y.diff(x, 2) ** 2
    >>> _by_schwarzian(left + 4 * y.diff(x) ** 2 - 4 * y.diff(x) ** 4, y, x)[0].rhs
    (C1*exp(-x) + exp(x)/2)/(C2*exp(-x) + C3*exp(x)/2)
    """
    equation = _equation(ode)
    w, e = _jets(equation, dependent, independent)
    if (form := schwarzian_form(e, w, independent)) is None:
        return []
    form = replace(form, f=form.f.subs(w[0], dependent), g=form.g.subs(w[0], dependent))
    names = _fresh(equation, ["v", "s", "u", "w", "C1", "C2", "C3"])
    if partial:
        return [schwarzian_left(form, dependent, independent, names)]
    variables = (dependent, independent, symbols(names[4:]))
    solution = schwarzian_solution(form, *variables, _linear, lambda f, t: _quadrature(f, t, t))
    return [] if solution is None else [solution]


def _exchanged(equation: Expr, dependent: Expr, independent: Symbol, X: Expr) -> Expr:
    """The equation for x = X(t) as a function of t = y: d/dx = (1/X') d/dt.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> y, X = Function("y")(x), Function("X")(t)
    >>> _exchanged(y.diff(x, 2) + y.diff(x) ** 3, y, x, X)
    -Derivative(X(t), (t, 2))/Derivative(X(t), t)**3 + Derivative(X(t), t)**(-3)
    """
    (t,) = X.args
    order = ode_order(equation, dependent)
    derivatives = [t, 1 / X.diff(t)]
    for _ in range(order - 1):
        derivatives.append(derivatives[-1].diff(t) / X.diff(t))
    for k in range(order, 0, -1):
        equation = equation.subs(dependent.diff(independent, k), derivatives[k])
    return equation.subs(dependent, t).subs(independent, X)


def _by_exchange(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 2 that is linear, or linear in x**2, for x as a
    function of y (PZ 2.6.2.3, #218): solved so (_linear, _by_square), the
    solutions x = R(y) or x**2 = R(y). [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_exchange(y.diff(x, 2) + y.diff(x) ** 3, y, x)
    [Eq(x, C1 + C2*y(x) + y(x)**2/2)]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 2:
        return []
    t = Dummy("t")
    X = Function(_fresh(equation, ["X"])[0])(t)  # pylint: disable=not-callable
    exchanged = fraction(together(_exchanged(equation, dependent, independent, X)))[0]
    if exchanged.has(dependent):
        return []
    solutions = _linear(exchanged, X, t) or _by_square(exchanged, X, t)
    return [
        Eq(s.lhs.subs(X, independent), s.rhs.subs(t, dependent))
        for s in solutions
        if isinstance(s, Eq) and not s.rhs.has(X)
    ]


def _by_first_integral(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, search: bool = True
) -> list[Solution]:
    """An exact ODE of order >= 2 (the total derivative of F(x, y, ...,
    y^(n-1)), ode_classes.first_integral; PZ 3.4.3.35, #218): F = C1
    solved by integrate_ode (search=False: without symmetries), its constants
    C2, C3, ... [] otherwise or if the ODE of lower order is not solved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_first_integral(y * y.diff(x, 2) + y.diff(x) ** 2, y, x)
    [Eq(x, C2 + y(x)**2/(2*C1))]
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 2:
        return []
    ys = symbols(f"_y0:{n + 1}", cls=Dummy)
    plain = equation
    for k in range(n, 0, -1):
        plain = plain.subs(dependent.diff(independent, k), ys[k])
    plain = plain.subs(dependent, ys[0])
    F = first_integral(fraction(together(plain))[0], independent, ys)
    if F is None or not F.has(ys[n - 1]):
        return []
    K = Symbol(_fresh(equation, ["K"])[0])
    reduced = F.subs({ys[k]: dependent.diff(independent, k) for k in range(n)}) - K
    try:
        method = _general_solution if search else _directly_solved
        solutions = method(reduced, dependent, independent)
    except NotImplementedError:
        return []
    own = _constants(solutions) - equation.free_symbols
    new = {c: Symbol(f"C{int(c.name[1:]) + 1}") for c in own}
    return _renamed(solutions, new | {K: Symbol("C1")})


def _second_order_by_emden_fowler(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """A generalized Emden-Fowler equation y'' = A x**n y**m y'**l mapped by
    discrete transformations (ode_classes.emden_fowler_path, #218) to an
    autonomous or y-free one, that solved, and its solutions mapped back as
    curves. [] if it is no such equation, no chain reaches one, or a step
    fails.

    >>> from sympy import Function, Rational, symbols
    >>> x, A = symbols("x A")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - A * x**-5 * y**2
    >>> [type(s).__name__ for s in _second_order_by_emden_fowler(ode, y, x)]
    ['ParametricSolution', 'ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 3 or len(branches) != 1:
        return []
    parameters = emden_fowler_parameters(branches[0], independent, w[0], w[1])
    if parameters is None or (path := emden_fowler_path(parameters)) is None:
        return []
    A, n, m, l = emden_fowler_image(parameters, path)
    image = dependent.diff(independent, 2) - (
        A * independent**n * dependent**m * dependent.diff(independent) ** l
    )
    try:
        solutions = _general_solution(image, dependent, independent)
    except NotImplementedError:
        return []
    result: list[Solution] = []
    for solution in solutions:
        curve = _curve(solution, dependent, independent)
        if curve is None:
            return []
        back = emden_fowler_back(curve, path)
        # the fractional powers of the back transformation: a curve may lie
        # on another branch of them
        if curve_satisfies(_equation(ode), back, independent, dependent, 2):
            result.append(ParametricSolution(*back))
    return result


def _first_order_by_inherited(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, timeout: float = 10.0
) -> list[Solution]:
    """A first-order ODE integrated by inherited_symmetries (#158): [] if it
    is of higher order, holds arbitrary functions (their derivatives make
    the second-order equation large), the Janet basis of the derivative
    takes longer than timeout seconds, or no inherited symmetry integrates
    it. Usually much faster than the ansatz of lie_symmetries for the
    infinite algebra of a first-order ODE.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _first_order_by_inherited(y.diff(x) - 2 * y / x, y, x)
    [Eq(y(x), C1*x**2)]
    >>> _first_order_by_inherited(y.diff(x, 2), y, x)
    []
    """
    # pylint: disable=import-outside-toplevel  # first_order imports symmetries
    from delierium.first_order import inherited_symmetries
    from delierium.janet_basis import LimitExceededError

    equation = _equation(ode)
    if ode_order(equation, dependent) != 1 or any(
        f != dependent for f in equation.atoms(AppliedUndef)
    ):
        return []
    try:
        generators = inherited_symmetries(equation, dependent, independent, timeout=timeout)
        return _integrated(ode, dependent, independent, generators) if generators else []
    except (NotImplementedError, LimitExceededError, ValueError):
        return []


# the classes of second and third order whose groups are not solvable (Schwarz,
# Theorem 6.4): sl(3), sl(2), sl(2), the groups of v''' = 0 and of the
# Schwarzian derivative
_NOT_SOLVABLE = frozenset({"S^2_8", "S^2_{3,1}", "S^2_{3,2}", "S^3_7", "S^3_6"})


def _symmetry_class(symmetries: Any) -> str | None:
    """The symmetry class of a LieSymmetries, None if it is not found.

    >>> from sympy import Function, symbols
    >>> from delierium.symmetries import LieSymmetries
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _symmetry_class(LieSymmetries(y.diff(x, 2), y, x))
    'S^2_8'
    """
    try:
        return symmetries.symmetry_class()
    except (NotImplementedError, ValueError):
        return None


def _lie_solved(ode: Expr | Eq, y: Expr, symmetries: Any) -> list[Solution] | None:
    """lie_solve, None if it fails in any way: it is tried in addition to
    the generators, and its failure means only that it does not help.

    >>> from sympy import Function, symbols
    >>> from delierium.symmetries import LieSymmetries
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _lie_solved(y.diff(x, 2), y, LieSymmetries(y.diff(x, 2), y, x))
    [Eq(y(x), C1*x + C2)]
    """
    try:
        return lie_solve(ode, y, symmetries)
    except Exception:  # pylint: disable=broad-exception-caught
        return None


def _integrated(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    timeout: float | None = None,
) -> list[Solution]:
    """integrate_ode by the generators alone, without lie_solve.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _integrated(y.diff(x, 2), y, x, [(1, 0), (0, 1)])
    [Eq(y(x), C1*x + C2)]
    """
    expression, w, branches = _solved(ode, dependent, independent)
    if generators is None:
        from delierium.symmetries import LieSymmetries  # pylint: disable=import-outside-toplevel

        generators = LieSymmetries(expression, dependent, independent, timeout=timeout).generators()
    gens = _independent(_generators(generators, dependent, w[0]), independent, w[0])
    result: list[Solution] = []
    for rhs in branches:
        integration, relations = _integration(_Level(independent, w, rhs, gens))
        for relation in relations:
            constants = sorted(integration.used, key=str)
            if isinstance(relation, ParametricSolution):
                result.append(_named(relation, constants))
                continue
            relation = _explicit(relation.subs(w[0], dependent), dependent)
            result.append(
                _renumbered(Eq(relation.lhs, _absorbed(relation.rhs, constants)), constants)
            )
    return result


def _integration(level: _Level) -> tuple[_Integration, list[Solution]]:
    """The level solved by the generators alone, else also with the reduced
    ODEs integrated anew (Hydon 6.2, #43): that may take long, and the first
    try keeps the solutions and their time where it is not needed.

    >>> from sympy import symbols
    >>> x, w0, w1, w2, w3 = symbols("x w0 w1 w2 w3")
    >>> _integration(_Level(x, [w0, w1, w2, w3], w2 / x, [(0, 1)]))[1]
    [Eq(w0, C1*x + C2*x**3/6 + C3)]
    """
    try:
        integration = _Integration()
        return integration, integration.solve(level)
    except NotImplementedError:
        integration = _Integration(anew=True)
        return integration, integration.solve(level)


def _named(curve: ParametricSolution, constants: Sequence[Symbol]) -> ParametricSolution:
    """The curve with the parameter p (or p1, ... if p occurs) and the
    constants absorbed and renumbered.

    >>> from sympy import exp, symbols
    >>> q, c2, c5 = symbols("q C2 C5")
    >>> _named(ParametricSolution(q, q + c5, exp(c2 + q)), [c2, c5])
    ParametricSolution(parameter=p, x=C2 + p, y=C1*exp(p))
    """
    name = _fresh(curve.x + curve.y, ["p"])[0]
    p = Symbol(name)
    # both at once: a constant is absorbed only if it occurs in exponentials in both
    pair = Tuple(curve.x, curve.y).xreplace({curve.parameter: p})
    named = _renumbered(_absorbed(pair, constants), constants)
    return ParametricSolution(p, named[0], named[1])


def _renumbered[B: Basic](relation: B, constants: Sequence[Symbol]) -> B:
    """The constants of relation renamed C1, C2, ... in their order.

    >>> from sympy import Eq, symbols
    >>> x, c1, c3 = symbols("x C1 C3")
    >>> _renumbered(Eq(x, c1 + c3), [c1, c3])
    Eq(x, C1 + C2)
    """
    present = sorted((c for c in constants if relation.has(c)), key=lambda c: int(c.name[1:]))
    return relation.xreplace({c: Symbol(f"C{k + 1}") for k, c in enumerate(present)})


def _explicit(relation: Eq, y: Expr) -> Eq:
    """y = ... if relation has a single solution for y, else relation.

    >>> from sympy import Eq, Function, log, symbols
    >>> x, c = symbols("x c")
    >>> y = Function("y")(x)
    >>> _explicit(Eq(log(y), c * x), y)
    Eq(y(x), exp(c*x))
    """
    try:
        solutions = solve(relation, y)
    except NotImplementedError:
        return relation
    if len(solutions) == 1 and not solutions[0].has(Integral):
        return Eq(y, solutions[0])
    return relation


def _dimension_and_order(symmetry_class: str) -> tuple[int, int]:
    """The order of the equations of a symmetry class and the dimension of
    their symmetry group, from its name S^order_{dimension,k}.

    >>> _dimension_and_order("S^2_{3,1}"), _dimension_and_order("S^3_7")
    ((3, 2), (7, 3))
    """
    match = re.fullmatch(r"S\^(\d+)_\{?(\d+)(,\d+)?\}?", symmetry_class)
    if match is None:
        raise ValueError(f"not a symmetry class: {symmetry_class}")
    return int(match.group(2)), int(match.group(1))


def _constants(relations: Sequence[Solution]) -> set[Symbol]:
    """The integration constants C1, C2, ... in relations.

    >>> from sympy import symbols
    >>> u, C1, C2 = symbols("u C1 C2")
    >>> sorted(_constants([Eq(u, C1 + C2 * u)]), key=str)
    [C1, C2]
    """
    symbols_ = set().union(*(r.free_symbols for r in relations))
    return {s for s in symbols_ if re.fullmatch(r"C\d+", s.name) is not None}


def _canonical_solutions(equation: Expr, v: Expr, order: int) -> list[Solution]:
    """The general solution of a canonical form in v(u): integrate_ode, or
    dsolve if that fails; NotImplementedError unless it has order
    constants (dsolve may give a particular solution only).

    >>> from sympy import Function, Symbol
    >>> u = Symbol("u")
    >>> v = Function("v")(u)
    >>> _canonical_solutions(v.diff(u, 2), v, 2)
    [Eq(v(u), C1*u + C2)]
    """
    u = v.args[0]
    solutions: list[Solution]
    try:
        # not integrate_ode: its fallback would come back here
        solutions = _integrated(equation, v, u)
    except NotImplementedError:
        solved = dsolve(equation, v)
        solutions = solved if isinstance(solved, list) else [solved]
    if not solutions or any(len(_constants([s])) < order for s in solutions):
        raise NotImplementedError(f"no general solution of the canonical form {equation}")
    return solutions


def lie_solve(ode: Expr | Eq, y: Expr, symmetries: Any = None) -> list[Solution]:
    """The general solution of a second or third order ODE in y(x) by the
    canonical form of its symmetry class (see the module docstring, 4.): Eq(y, ...)
    where y can be solved for, implicit relations or ParametricSolution otherwise, with constants
    C1, C2, ... NotImplementedError if the class has too few symmetries or
    its canonical form is not found or not solved. symmetries: the
    LieSymmetries of ode, if already computed.

    Hydon, Example 4.1, a linear equation: the eight point symmetries of
    y'' = 0 (class S^2_8; sl(3) is not solvable):

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> lie_solve(y.diff(x, 2) - (3 / x - 2 * x) * y.diff(x) - 4 * y, y)
    [Eq(y(x), C1*exp(-x**2)/(2*C2) + x**2/(2*C2) - 1/(2*C2))]

    y''' = 3 y''**2/(2 y') - 2 w**2 y' (class S^3_6, the Schwarzian derivative):

    >>> w = symbols("w", positive=True)
    >>> lie_solve(y.diff(x, 3) - 3 * y.diff(x, 2) ** 2 / (2 * y.diff(x)) + 2 * w**2 * y.diff(x), y)
    [Eq(y(x), (2*C1*C3*w*exp(2*w*x) + C1 + 2*C2*w*exp(2*w*x))/(2*C3*w*exp(2*w*x) + 1))]
    """
    ode = _equation(ode)
    form = canonical_form(ode, y, symmetries)
    dimension, order = _dimension_and_order(form.symmetry_class)
    if dimension < order:
        raise NotImplementedError(f"{form.symmetry_class}: too few symmetries to integrate")
    if form.equation is None:
        raise NotImplementedError(f"{form.symmetry_class}: x and y not solved for")
    # fresh names: the dependent function may be called u or v
    u = Dummy("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    equation = form.equation.xreplace({Symbol("u"): u})
    return back_transform(_canonical_solutions(equation, v, order), (form.sigma, form.rho), y, v)


def back_transform(
    solutions: Solution | Iterable[Solution],
    transformation: tuple[Expr, Expr],
    y: Expr,
    v: Expr,
) -> list[Solution]:
    """Solutions of transform_ode(ode, y, transformation, v) as solutions of ode
    (MathLie's BackTrafoCanonical, #192): an Eq in u and v(u) becomes the
    relation sigma(x, y), rho(x, y) in their place, solved for y where it has a
    single solution; a curve u(p), v(p) becomes the curves x(p), y(p) with
    sigma(x, y) = u(p), rho(x, y) = v(p) (NotImplementedError if these are not
    solved for x and y). transformation = (sigma, rho) in x and y(x) or a
    symbol named like y.

    >>> from sympy import Eq, Function, log, symbols
    >>> x, u, p, c1, c2 = symbols("x u p C1 C2")
    >>> y, v = Function("y")(x), Function("v")(u)
    >>> back_transform(Eq(v, c1 + c2 * u), (log(x), y / x), y, v)
    [Eq(y(x), x*(C1 + C2*log(x)))]
    >>> back_transform(ParametricSolution(p, p, p**2), (y, x), y, v)
    [ParametricSolution(parameter=p, x=p**2, y=p)]
    """
    if isinstance(solutions, Eq | ParametricSolution):
        solutions = [solutions]
    x, u = y.args[0], v.args[0]
    ys, V = plain_symbol(y), Dummy("v")
    sigma, rho = (e.xreplace({y: ys}) for e in transformation)
    result: list[Solution] = []
    for s in solutions:
        if isinstance(s, ParametricSolution):
            result.extend(_through(s, sigma, rho, x, ys))
            continue
        relation = s.xreplace({v: V}).xreplace({u: sigma, V: rho}).xreplace({ys: y})
        result.append(_explicit(relation, y))
    return result


def _through(
    curve: ParametricSolution, r: Expr, s: Expr, x: Symbol, y: Symbol
) -> list[ParametricSolution]:
    """The curves x(p), y(p) with r(x, y) = curve.x, s(x, y) = curve.y;
    NotImplementedError if r, s are not solved for x, y (the curve
    expressions are kept out of solve: they may hold integrals).

    >>> from sympy import exp, symbols
    >>> x, y, p = symbols("x y p")
    >>> _through(ParametricSolution(p, p, p), x, exp(y), x, y)
    [ParametricSolution(parameter=p, x=p, y=log(p))]
    """
    a, b = Dummy("a"), Dummy("b")
    message = f"r = {r}, s = {s} not solved for {x}, {y}"
    try:
        solutions = solve([r - a, s - b], [x, y], dict=True)
    except NotImplementedError as e:
        raise NotImplementedError(message) from e
    values = {a: curve.x, b: curve.y}
    curves = [
        replace(curve, x=z[x].xreplace(values), y=z[y].xreplace(values))
        for z in solutions
        if x in z and y in z
    ]
    if not curves:
        raise NotImplementedError(message)
    return curves
