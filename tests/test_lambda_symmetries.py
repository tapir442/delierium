"""lambda-symmetries of second-order ODEs (#155)."""

import random

import pytest
from sympy import (
    Dummy,
    Eq,
    Function,
    Integral,
    Rational,
    S,
    atan,
    exp,
    solve,
    symbols,
)
from sympy.core.function import AppliedUndef

from delierium import PartialSolution, integrate_ode
from delierium.integration import _by_lambda_symmetry, _lambda_reduced
from delierium.lambda_symmetries import lambda_reduction
from tests.polyanin_zaitsev import HERE, equations, x, y

BY_NUMBER = {e.number: e for e in equations()}
LEFT_OVER = (HERE / "lambda.txt").read_text(encoding="utf-8").split()
first, second = y.diff(x), y.diff(x, 2)


def concrete(e):
    """e with known functions for f, g, h and random numbers for the parameters."""
    known = {"f": lambda t: 1 + t / 3, "g": lambda t: atan(t) + 2, "h": lambda t: 2 + t**2 / 5}
    for name, value in known.items():
        e = e.replace(Function(name), value)
    e = e.doit()
    rng = random.Random(5)
    names = sorted(e.free_symbols - {x}, key=str)
    return e.subs({s: Rational(rng.randint(12, 29), 10) for s in names})


def vanishes(e):
    """e = 0 at random points of x, y, y', y''."""
    jet = symbols("Y0:3", cls=Dummy)
    for k in (2, 1):
        e = e.subs(y.diff(x, k), jet[k])
    e = e.subs(y, jet[0])
    rng = random.Random(7)
    for _ in range(3):
        point = {v: Rational(rng.randint(5, 19), 10) for v in (x, *jet)}
        value = e.subs(point).evalf(20)
        assert value.is_number and not value.has(AppliedUndef)
        if abs(value) > 1e-10:
            return False
    return True


def follows(ode, found):
    """The equation that remains, differentiated or with u(x, y) put in, is
    the ODE times a factor."""
    if found.substitution is None:
        assert found.equation.rhs.name == "C1"
        left = found.equation.lhs.diff(x)
    else:
        u, left = found.substitution, found.equation.lhs - found.equation.rhs
        (v,) = u.lhs.args
        # d/ds = (1/y') d/dx for s = y
        rate = S.One if v == x else first
        by_v = u.rhs.diff(x) / rate
        left = left.subs(u.lhs.diff(v, 2), by_v.diff(x) / rate).subs(u.lhs.diff(v), by_v)
        left = left.subs(u.lhs, u.rhs).subs(v, x if v == x else y)
    left, ode = concrete(left.doit(integrals=False)), concrete(ode)
    factor = left.expand().coeff(second) / ode.expand().coeff(second)
    assert not vanishes(factor)
    return vanishes(left - factor * ode)


@pytest.mark.parametrize("number", LEFT_OVER)
def test_equation_that_remains(number):
    ode = BY_NUMBER[number].parsed()
    (found,) = _lambda_reduced(ode, y, x)
    assert follows(ode, found)


def test_the_check_sees_a_wrong_equation():
    ode = BY_NUMBER["2.8.1.32"].parsed()
    (found,) = _lambda_reduced(ode, y, x)
    wrong = PartialSolution((), Eq(found.equation.lhs + y, found.equation.rhs), None)
    assert not follows(ode, wrong)


def test_condition_for_lambda():
    """D lambda + lambda**2 = f_y + lambda f_y' (Muriel, Romero)."""
    X, Y, p, q = jet = symbols("x y p q", positive=True)
    f, g = Function("f"), Function("g")
    # 2.9.3.12
    rhs = (p**2 - (f(X) * Y**2 + g(X)) * p - f(X).diff(X) * Y**3 + g(X).diff(X) * Y) / Y
    lam = lambda_reduction(rhs, jet, lambda e, t: e.integrate(t)).lam
    total = lam.diff(X) + p * lam.diff(Y) + rhs * lam.diff(p)
    assert (total + lam**2 - rhs.diff(Y) - lam * rhs.diff(p)).doit().expand() == 0
    assert q not in lam.free_symbols


def test_none():
    X, Y, p, _ = jet = symbols("x y p q", positive=True)
    for rhs in (X * Y**3 + p * Y, p**3 * Y + X, exp(p)):
        assert lambda_reduction(rhs, jet, lambda e, t: e.integrate(t)) is None
    assert _lambda_reduced(second - x * y, y, x) == []  # linear


def test_fin_with_arbitrary_conductivity():
    """(k(y) y')' = h(y) with k = h': u = h(y) is linear (Orhan 2026, condition (15))."""
    h = Function("h")
    ode = (h(y).diff(x)).diff(x) - h(y)
    (solution,) = _by_lambda_symmetry(ode.doit(), y, x)
    assert solution.lhs == h(y)
    assert (solution.rhs.diff(x, 2) - solution.rhs).expand() == 0
    assert len(solution.rhs.free_symbols) == 3


def test_partial():
    f = Function("f")
    (found,) = integrate_ode(BY_NUMBER["2.8.1.31"].parsed(), y, x, partial=True)
    assert isinstance(found, PartialSolution) and found.equation.lhs.has(first)
    # solved: no partial result
    (solution,) = integrate_ode(y * second + first**2 - y**2 / 2 + x, y, x, partial=True)
    assert isinstance(solution, Eq)
    # an integral of an arbitrary function stays
    (found,) = _lambda_reduced(second - f(y) * first - x, y, x)
    assert found.equation.lhs.has(Integral)
    assert solve(found.equation, first)
