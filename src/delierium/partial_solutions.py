"""Partial results for linear ODEs (#276): some solutions y_1 ... y_m of L y =
0 are known, but not all. With the monic operator M of order m that vanishes on
them, L = Q o M, and L y = R is the pair

    Q u = R (order n - m),   M y = u.

PartialSolution holds the y_i and both equations. If no y_i is known, but
solutions z of the adjoint equation are (integrating factors: z L y is the
derivative of an expression linear in y), each of them lowers the order by one:
M y = u with constants in u, L = Q o M with Q solved (integrated).
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Function,
    S,
    Symbol,
    binomial,
    cancel,
    exp,
    expand,
    lcm,
    log,
    symbols,
    together,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import TrigonometricFunction
from sympy.polys.polyerrors import BasePolynomialError

from delierium.kernel_factors import (
    _divided,
    _normal,
    _vanishes,
    circular_solutions,
    kernel_factor,
)
from delierium.ode_classes import (
    _exp_integral,
    _rational_operator,
    _right_factors,
    characteristic_basis,
    exponential_solutions,
    linear_solution,
    polynomial_solution,
)

type Quadrature = Callable[[Expr, Symbol], Expr]


@dataclass(frozen=True)
class PartialSolution:
    """What is known of an ODE whose general solution is not found.

    Linear, L y = R: linearly independent solutions of L y = 0, the equation
    that remains, of lower order in a new function u, and u in terms of y.
    Each solution of the equation gives solutions y of the substitution.
    Without known solutions (integrating factors only) the equation is one in
    y with constants C1, ... on the right side, and the substitution None.

    Not linear, second order with arbitrary functions
    (delierium.remaining_equations): no solutions, and an equation of first
    order, in y with C1 (substitution None) or in u(x), or in u(s) with s in
    variable, s in terms of x and y. The substitution is then a first-order
    equation for y.

    Not linear, order three or more: the same with an equation of one order
    less (delierium.order_reductions), or first integrals
    (delierium.first_integrals): an equation in y with constants, the last
    one alone on the right side, the substitution None. For the Schwarzian
    type 2 y' y^(3) - 3 y''**2 = f(x) y'**2 + g(y) y'**4 (delierium.by_linear)
    two linear equations, equation for u1(x), u2(x) and second for w1(s),
    w2(s), s in variable; the substitution is then the general solution in
    terms of these, any two independent solutions of each. For an ODE of
    second degree with a linear derivative (delierium.by_derivative) this
    linear equation of one order more: the ODE relates its constants."""

    solutions: tuple[Expr, ...]
    equation: Eq
    substitution: Eq | None
    variable: Eq | None = None
    second: Eq | None = None


def _applied(a: Sequence[Expr], f: Expr, x: Symbol) -> Expr:
    return Add(*(c * f.diff(x, k) for k, c in enumerate(a)))


def _solves(a: Sequence[Expr], f: Expr, x: Symbol) -> bool:
    t = Dummy("x", positive=True)
    return _vanishes([(c * f.diff(x, k)).subs(x, t) for k, c in enumerate(a)])


def _factor_solutions(M: Sequence[Expr], x: Symbol, quadrature: Quadrature) -> Iterator[Expr]:
    """All solutions of the right factor M y = 0 if it is solved, else those
    known."""
    c = symbols(f"C1:{len(M) + 1}", cls=Dummy)
    general = linear_solution(M, S.Zero, x, Dummy("y"), c, quadrature)
    if general is None:
        yield from _known_solutions(M, x, quadrature)
        return
    for k in c:
        yield general.rhs.subs({j: int(j == k) for j in c})


def _known_solutions(a: Sequence[Expr], x: Symbol, quadrature: Quadrature) -> Iterator[Expr]:
    """Solutions of y^(n) + sum a_k y^(k) = 0: all for constant coefficients
    and Euler's equation (characteristic_basis), sinh, cosh, sin, cos
    (circular_solutions), those free of a function in the
    coefficients (kernel_factor), a polynomial, else exponential ones, else
    those of the first-order right factors."""
    if (basis := characteristic_basis(a, x)) is not None:
        yield from basis
        return
    if circular := circular_solutions(a, x):
        yield from circular
        return
    found = False
    if (factors := kernel_factor(a, x)) is not None:
        M = factors[1][:-1]
        solutions = list(_factor_solutions(M, x, quadrature))
        yield from solutions
        if len(solutions) == len(M):
            return
        found = bool(solutions)
    if (P := polynomial_solution(a, x)) is not None:
        found = True
        yield P
    if not found:
        for w in dict.fromkeys(exponential_solutions(a, x)):
            found = True
            yield _exp_integral(w, x, quadrature)
    if not found and (L := _rational_operator(a, x)) is not None:
        for factor in _right_factors(L):
            yield _exp_integral(-factor.coefficients[0], x, quadrature)


def partial_solution(
    a: Sequence[Expr], R: Expr, x: Symbol, y: Expr, quadrature: Quadrature
) -> PartialSolution | None:
    """The PartialSolution of y^(n) + sum a_k y^(k) = R, None if no solution
    of the homogeneous equation is found.

    >>> from sympy import integrate
    >>> x, a = symbols("x a")
    >>> f, y = Function("f")(x), Function("y")(x)
    >>> found = partial_solution([-a * f, (a * x) * f, S.Zero], S.Zero, x, y, integrate)
    >>> found.solutions  # handbook 3.1.9.9
    (x,)
    >>> print(found.substitution)
    Eq(u(x), Derivative(y(x), x) - y(x)/x)
    >>> print(found.equation)
    Eq(Derivative(u(x), (x, 2)) + Derivative(u(x), x)/x + (a*x**3*f(x) - 1)*u(x)/x**2, 0)
    """
    L = [*a, S.One]
    M: list[Expr] = [S.One]
    solutions: list[Expr] = []
    try:
        for f in _known_solutions(a, x, quadrature):
            v = _applied(M, f, x)
            if len(M) == len(a) or not _solves(L, f, x) or _solves(M, f, x):
                continue
            # (D - w) M, w = v'/v, vanishes on f too
            w = _normal(cancel(v.diff(x) / v), x)
            M = [
                _normal((M[k - 1] if k else S.Zero) + (c.diff(x) - w * c), x)
                for k, c in enumerate([*M, S.Zero])
            ]
            solutions.append(f)
        if not solutions:
            return None
        Q, rest = _divided(L, M, x)
    except BasePolynomialError:
        return None
    if rest:
        return None
    names = {s.name for e in (*L, R, y) for s in e.free_symbols} | {
        g.func.__name__ for e in (*L, R, y) for g in e.atoms(Function)
    }
    name = next(n for n in ("u", *(f"u{k}" for k in range(1, 100))) if n not in names)
    u = Function(name)(x)  # pylint: disable=not-callable
    equation = Eq(_applied([_normal(c, x) for c in Q], u, x), R)
    return PartialSolution(tuple(solutions), equation, Eq(u, _applied(M, y, x)))


def _cleared(a: Sequence[Expr]) -> list[Expr]:
    """p (D^n + sum a_k D^k) without denominators, p their least common
    multiple: the adjoint is much smaller than that of the monic operator."""
    fractions = [together(c).as_numer_denom() for c in a]
    p = lcm([d for _, d in fractions])
    return [expand(c * cancel(p / d)) for c, d in fractions] + [expand(p)]


def _integrating_factors(c: Sequence[Expr], x: Symbol, quadrature: Quadrature) -> Iterator[Expr]:
    """Solutions z of the adjoint sum (-1)^k (c_k z)^(k) = 0. 1 and x are tested
    numerically; others are searched only for coefficients without exp, log,
    sin, sinh, ... of x, where simplification may not end (PZ 3.1.8.96), by
    kernel_factor and, with an arbitrary function, exponential solutions.

    >>> from sympy import integrate
    >>> x = symbols("x")
    >>> f = Function("f")(x)
    >>> list(_integrating_factors([f.diff(x), f, S.Zero, S.One], x, integrate))
    [1]
    """
    n = len(c) - 1
    adjoint = [
        Add(*((-1) ** k * binomial(k, j) * c[k].diff(x, k - j) for k in range(j, n + 1)))
        for j in range(n + 1)
    ]
    simple = [z for z in (S.One, x) if _solves(adjoint, z, x)]
    if simple:
        yield from simple
        return
    slow = (exp, log, TrigonometricFunction, HyperbolicFunction)
    if any(g.has(x) for e in c for g in e.atoms(*slow)):
        return
    b = [_normal(e / adjoint[-1], x) for e in adjoint[:-1]]
    found = False
    if (factors := kernel_factor(b, x)) is not None:
        for z in _factor_solutions(factors[1][:-1], x, quadrature):
            found = True
            yield z
    if not found and any(e.has(AppliedUndef) for e in c):
        for w in dict.fromkeys(exponential_solutions(b, x)):
            yield _exp_integral(w, x, quadrature)


def integrated(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    a: Sequence[Expr],
    R: Expr,
    x: Symbol,
    constants: Sequence[Symbol],
    quadrature: Quadrature,
) -> tuple[list[Expr], Expr] | None:
    """The coefficients b_k and u of y^(n-m) + sum b_k y^(k) = u, to which
    y^(n) + sum a_k y^(k) = R is integrated by m < n integrating factors, the
    last m constants in u; None if none is found. For each z

        sum_(j < k) (-1)^j (c_k z)^(j) y^(k-1-j) = C + int z p R dx,

    c_k the coefficients times p (_cleared); the higher derivatives are
    eliminated from these m equations.

    >>> from sympy import integrate
    >>> x, C1 = symbols("x C1")
    >>> f = Function("f")(x)
    >>> integrated([f.diff(x), f, S.Zero], x, x, [C1], integrate)  # handbook 3.1.9.25
    ([f(x), 0], C1 + x**2/2)
    """
    n = len(a)
    rows: list[tuple[list[Expr], Expr]] = []
    try:
        c = _cleared(a)
        for z in _integrating_factors(c, x, quadrature):
            if len(rows) == n - 1:
                break
            # divided by z: (c_k z)^(j) / z by w = z'/z, free of the integrals in z
            w = _normal(z.diff(x) / z, x)
            row = [S.Zero] * n
            for k in range(1, n + 1):
                term = c[k]
                for j in range(k):
                    row[k - 1 - j] += (-1) ** j * term
                    term = term.diff(x) + w * term
            u = (constants[-1 - len(rows)] + quadrature(_normal(z * c[-1] * R, x), x)) / z
            for b, v in rows:
                # b has the leading coefficient 1 and one derivative less than the row before
                lead = row.pop()
                row = [e - lead * d for e, d in zip(row, b, strict=True)]
                u -= lead * v
            lead = _normal(row[-1], x)
            if lead == 0 or _solves([lead], S.One, x):
                continue
            rows.append(([_normal(e / lead, x) for e in row[:-1]], u / lead))
    except BasePolynomialError:
        return None
    if not rows:
        return None
    return rows[-1]
