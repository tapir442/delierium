"""Modified Emden-Fowler equations y'' = k y'/x + A x**n y**m in z = x**(k + 1)
(handbook 2.6.1, #276)."""

import pytest
from sympy import Eq, Function, Rational, sqrt, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.integration import _by_power_of_x
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, C1 = symbols("A C1")


@pytest.mark.parametrize("number", ["2.6.1.3", "2.6.1.16", "2.6.1.17", "2.6.1.27", "2.6.1.45"])
def test_integrate_ode(number):
    """2.6.1.3 has relations, the others have curves."""
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for s in solutions:
        assert isinstance(s, Eq if number == "2.6.1.3" else ParametricSolution)
        assert len(constants(s)) == 2
        assert residual(ode, s, 2)


def test_the_residual_finds_another_k():
    ode = BY_NUMBER["2.6.1.16"].parsed()
    for s in _by_power_of_x(ode, y, x):
        assert not residual(ode + y.diff(x) / 100, s, 2)
    ode = BY_NUMBER["2.6.1.3"].parsed()
    for s in _by_power_of_x(ode, y, x):
        with pytest.raises(AssertionError):
            residual(ode + y.diff(x) / 100, s, 2)


def test_constants_get_other_names():
    ode = y.diff(x, 2) + 2 * y.diff(x) / x - C1 * x**-5 / sqrt(y)
    solutions = _by_power_of_x(ode, y, x)
    assert solutions
    assert all(symbols("C2") in s.y.free_symbols | s.x.free_symbols for s in solutions)
    for s in solutions:
        X, Y = (e.subs(C1, 3) for e in (s.x, s.y))
        assert residual(ode.subs(C1, 3), ParametricSolution(s.parameter, X, Y), 2)


@pytest.mark.parametrize(
    "rhs",
    [
        -y.diff(x) / x + A * x * y**2,  # k = -1: a logarithm
        2 * y.diff(x) / x + A * x**4 * y ** Rational(-5, 3),  # autonomous in z
        y.diff(x) + A * x * y**2,
        x * y**2 * y.diff(x) + A * y,
        y.diff(x) / x + Function("f")(y),
    ],
)
def test_other_equations(rhs):
    assert _by_power_of_x(y.diff(x, 2) - rhs, y, x) == []
