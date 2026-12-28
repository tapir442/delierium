"""Nonlinear ODEs with a linear derivative (#276, Polyanin-Zaitsev 2.8.1, 2.9.3.5,
3.5.4.5, 6, 10, 13)."""

import random

import mpmath
import pytest
from sympy import (
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    Pow,
    Rational,
    Symbol,
    cancel,
    cos,
    expand,
    lambdify,
    mathieuc,
    mathieucprime,
    mathieus,
    mathieusprime,
    ode_order,
    powsimp,
    simplify,
    symbols,
)

from delierium import PartialSolution, integrate_ode
from delierium.by_derivative import linear_derivative
from delierium.integration import _by_derivative
from tests.polyanin_zaitsev import HERE, equations, x, y
from tests.test_integration import constants

BY_NUMBER = {e.number: e for e in equations()}
MATHIEU = ["2.8.6.16", "2.8.6.40"]
SOLVED = [
    "2.8.1.55",
    "2.8.1.64",
    "2.8.1.81",
    "2.8.1.82",
    "2.8.3.48",
    "3.4.1.69",
    "3.4.1.87",
    "4.2.1.56",
]
LEFT_OVER = (HERE / "by_derivative.txt").read_text(encoding="utf-8").split()


def with_derivatives(e: Expr, order: int) -> tuple[Expr, list[Symbol]]:
    """e in symbols for y, y', ..., y^(order) and these."""
    jet = [Dummy(f"y{k}") for k in range(order + 1)]
    for k in range(order, 0, -1):
        e = e.subs(y.diff(x, k), jet[k])
    return e.subs(y, jet[0]), jet


def holds(ode: Expr, value: Expr) -> bool:
    """The ODE on y = value at three points with random parameters, from the
    Taylor coefficients of value with 40 digits."""
    order = ode_order(ode, y)
    e, jet = with_derivatives(ode, order)
    names = sorted((ode.free_symbols | value.free_symbols) - {x}, key=str)
    rng = random.Random(1)
    with mpmath.workdps(40):
        for _ in range(3):
            point = {v: Rational(rng.randint(31, 169), 100) for v in names}
            at = mpmath.mpf(rng.randint(31, 169)) / 100
            series = mpmath.taylor(lambdify(x, value.subs(point), "mpmath"), at, order)
            slopes = [c * mpmath.factorial(k) for k, c in enumerate(series)]
            left = lambdify([x, *jet], e.subs(point), "mpmath")(at, *slopes)
            size = 1 + max(abs(s) for s in slopes) ** 2
            if abs(left) > 1e-10 * size:
                return False
    return True


def holds_for_mathieu(ode: Expr, value: Expr) -> bool:
    """The ODE on y = value in Mathieu functions of a, q and z(x), no numbers in
    mpmath: with numbers for C, S, C', S' at x = 0, those of the constants in value
    also, and C'' = (2 q cos 2z - a) C, the ODE holds at x = 0. With its linear
    derivative (test_derivative_is_linear, test_linear_solution) it then holds."""
    order = ode_order(ode, y)
    e, jet = with_derivatives(ode, order)
    functions = {f for f in value.atoms(mathieuc, mathieus) if f.has(x)}
    ((a, q, z),) = {f.args for f in functions}
    s = {mathieuc: symbols("c0 c1"), mathieus: symbols("s0 s1")}
    prime = {mathieuc: mathieucprime, mathieus: mathieusprime}
    at_zero = {k(a, q, z.subs(x, 0)): s[k][0] for k in s}
    at_zero |= {prime[k](a, q, z.subs(x, 0)): s[k][1] for k in s}
    value = value.xreplace(at_zero)
    moving = {k: symbols(f"{k.__name__}0:2") for k in s}
    value = value.xreplace({k(a, q, z): moving[k][0] for k in s})
    rates = {}
    for f, d in moving.values():
        rates |= {f: d * z.diff(x), d: (2 * q * cos(2 * z) - a) * f * z.diff(x)}
    values = [value]
    for _ in range(order):
        last = values[-1]
        values.append(last.diff(x) + sum(last.diff(f) * r for f, r in rates.items()))
    start = {moving[k][i]: s[k][i] for k in s for i in (0, 1)} | {x: 0}
    left = e.subs(dict(zip(jet, values, strict=True))).subs(start)
    return simplify(left) == 0


@pytest.mark.parametrize("number", [*SOLVED, *MATHIEU, *LEFT_OVER])
def test_derivative_is_linear(number):
    """D E + lam E = A L: L = 0 where E = D E = 0."""
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    e, jet = with_derivatives(ode, order)
    top = Dummy("top")
    linear = linear_derivative(e, jet, x, top)
    assert linear.coeff(top) == 1
    assert all(linear.diff(v, w) == 0 for v in jet for w in jet)
    a = e.diff(jet[-1])
    total = e.diff(x) + sum(e.diff(v) * w for v, w in zip(jet, [*jet[1:], top], strict=True))
    # x x**(n - 1) = x**n, for a number n
    powers = {n: 5 for p in e.atoms(Pow) if p.base == x for n in p.exp.free_symbols}
    difference, e = (powsimp(expand(d.subs(powers))) for d in (a * linear - total, e))
    assert not cancel(difference / e).has(*jet, top)


@pytest.mark.parametrize("number", SOLVED)
def test_solved(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert solution.lhs == y
    assert len(constants(solution)) == ode_order(ode, y)
    assert holds(ode, solution.rhs)
    assert not holds(ode, solution.rhs + x**2 / 7)


@pytest.mark.parametrize("number", MATHIEU)
def test_mathieu(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = _by_derivative(ode, y, x)
    assert len(constants(solution)) == 2
    assert holds_for_mathieu(ode, solution.rhs)
    assert not holds_for_mathieu(ode, solution.rhs * 2)


@pytest.mark.parametrize("number", LEFT_OVER)
def test_linear_equation_that_remains(number):
    ode = BY_NUMBER[number].parsed()
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert isinstance(found, PartialSolution)
    assert found.substitution is None
    assert ode_order(found.equation, y) == ode_order(ode, y) + 1


def test_other_equations():
    f = Function("f")
    for left in (
        y * y.diff(x, 2) - y.diff(x) ** 2 + 1,
        y.diff(x, 2) + y**2,
        y.diff(x, 2) - x * y,
        2 * y * y.diff(x, 2) - y.diff(x) ** 2 + f(y),
    ):
        assert _by_derivative(left, y, x) == []
        assert _by_derivative(left, y, x, partial=True) == []
