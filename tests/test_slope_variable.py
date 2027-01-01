"""Equations y'' = f(y) x**k y'**l h(y') by a power or root of the slope (handbook 2.7.2 -
2.7.5, #276)."""

import pytest
from sympy import Eq, Function, Rational, S, cos, cosh, exp, sin, sinh, sqrt, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.integration import _second_order_by_slope_variable
from delierium.ode_classes import curve_is_real
from delierium.slope_variable import slope_variable_curves
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, C1, C2, a, b, w0, w1 = symbols("A C1 C2 a b w0 w1")

METHODS = [
    *(f"2.7.2.{n}" for n in range(41, 47)),  # y' = B sinh(u), B cosh(u), B sin(u)
    "2.7.3.8",  # separable
    "2.7.3.3",  # the same, x and y exchanged
    "2.7.3.9",  # Emden-Fowler, x**(-1/2)
    "2.7.3.6",  # Emden-Fowler, x and y exchanged
    *(f"2.7.3.{n}" for n in range(14, 18)),  # the root of y' - B, B - y'
    *(f"2.7.4.{n}" for n in range(1, 9)),
    *(f"2.7.5.{n}" for n in range(1, 9)),
]


@pytest.mark.parametrize("number", METHODS)
def test_integrate_ode(number):
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution)
        assert len(constants(s)) == 2
        assert residual(ode, s, 2)
        assert curve_is_real(ode, (s.parameter, s.x, s.y), x, y, 2)
        # the check finds another equation
        assert not residual(ode + y.diff(x, 2) / 100, s, 2)


@pytest.mark.parametrize(
    "rhs",
    [
        A * x * sinh(a * y + b) * y.diff(x) ** Rational(3, 2),
        3 * x * y.diff(x) / cos(2 * y + 1) ** 2,
        A * exp(a * y + b) * x**2 * y.diff(x),
        A * exp(a * y + b) * x * y.diff(x) ** Rational(3, 2),
        A * exp(2 * y + b) * y.diff(x) * sqrt(3 * y.diff(x) + 2) / sqrt(x),
        A * sqrt(4 * y.diff(x) ** 2 + 9) / (sqrt(x) * y**2),
    ],
)
def test_other_coefficients(rhs):
    ode = y.diff(x, 2) - rhs
    solutions = _second_order_by_slope_variable(ode, y, x)
    assert solutions
    assert all(residual(ode, s, 2) for s in solutions)


def test_constants_get_other_names():
    ode = y.diff(x, 2) - C1 * x * y.diff(x) / cosh(y) ** 2
    for s in _second_order_by_slope_variable(ode, y, x):
        X, Y = (e.subs(C1, 3) for e in (s.x, s.y))
        assert residual(ode.subs(C1, 3), ParametricSolution(s.parameter, X, Y), 2)


@pytest.mark.parametrize("number", ["2.7.3.4", "2.7.3.11"])
def test_linear_equations(number):
    """Linear in y or x: solved as such, by a relation."""
    ode = BY_NUMBER[number].parsed()
    assert all(isinstance(s, Eq) for s in integrate_ode(ode, y, x))


@pytest.mark.parametrize(
    "rhs",
    [
        A * x * exp(x + w0) * w1,
        A * x * sinh(w0) * w1,  # other exponents
        A * x**2 * sinh(w0) * w1 ** Rational(3, 2),
        A * x * sinh(w0**2) * w1 ** Rational(3, 2),
        A * x * sinh(x * w0) * w1 ** Rational(3, 2),
        A * x * sin(w0) ** -3 * w1,
        A * x * exp(w0) * w1**3,  # linear in x
        A * exp(w0) * w1 * sqrt(w1 - w0) / sqrt(x),
        A * sqrt(w1**2 + w1 + 1) / (sqrt(x) * w0**2),
        A * sqrt(-(w1**2) - 1) / (sqrt(x) * w0**2),  # never real
        A * x * w0**2,
        Function("f")(w0) * x * w1,
        w1 * x + w0,
        S.Zero,
    ],
)
def test_other_equations(rhs):
    assert list(slope_variable_curves(rhs, x, w0, w1, (C1, C2))) == []
