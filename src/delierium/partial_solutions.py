"""Partial results for linear ODEs (#276): some solutions y_1 ... y_m of L y =
0 are known, but not all. With the monic operator M of order m that vanishes on
them, L = Q o M, and L y = R is the pair

    Q u = R (order n - m),   M y = u.

PartialSolution holds the y_i and both equations.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass

from sympy import Add, Dummy, Eq, Expr, Function, S, Symbol, cancel, symbols
from sympy.polys.polyerrors import BasePolynomialError

from delierium.kernel_factors import _divided, _normal, _vanishes, kernel_factor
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
    """What is known of a linear ODE L y = R whose general solution is not
    found: linearly independent solutions of L y = 0, the equation that
    remains, of lower order in a new function u, and u in terms of y. Each
    solution of the equation gives solutions y of the substitution."""

    solutions: tuple[Expr, ...]
    equation: Eq
    substitution: Eq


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
    and Euler's equation (characteristic_basis), those free of a function in the
    coefficients (kernel_factor), a polynomial, else exponential ones, else
    those of the first-order right factors."""
    if (basis := characteristic_basis(a, x)) is not None:
        yield from basis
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
