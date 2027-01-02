"""Equations y'' = (a x**2 + b x + c) y**(-5/3) + k y**(-1/3) by a linear equation of order 4
for x(t) (handbook 2.7.1, 2.7.2, 2.8.1, #276)."""

import pytest
from sympy import Function, Rational, S, exp, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.five_thirds import five_thirds_curves
from delierium.integration import _second_order_by_five_thirds
from delierium.ode_classes import curve_is_real
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, B, C1, C2, a, k, w0, w1 = symbols("A B C1 C2 a k w0 w1")
F, G = Rational(-5, 3), Rational(-1, 3)
METHODS = [
    "2.8.1.8",  # all terms
    "2.8.1.9",  # the same, by 1/x
    "2.7.1.34",
    "2.7.1.35",
    "2.7.2.34",  # x and y exchanged
    "2.7.2.35",
    "2.7.1.37",  # by one_term
    "2.6.2.38",  # real for few values of the parameters
    "2.7.1.25",  # A + B x**(-2/3)
    "2.7.1.24",  # the same, by 1/x
    "2.7.2.24",  # x and y exchanged
    "2.7.2.25",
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
        assert curve_is_real(ode, (s.parameter, s.x, s.y), x, y, 2, 2000)
        # the check finds another equation
        assert not residual(ode + y.diff(x, 2) / 100, s, 2)


@pytest.mark.parametrize(
    ("rhs", "count"),
    [
        ((2 * x**2 + 3) * y**F + y**G, 1),  # two roots real, two imaginary
        ((x - x**2) * y**F, 1),  # complex roots
        ((1 + x - x**2) * y**F + 3 * y**G, 2),  # real roots
        ((1 + x - x**2) * y**F - 3 * y**G, 1),  # imaginary roots
        ((x + 1) * y**F + 2 * y**G, 1),  # no term x**2
        ((x + 1) * y**F - 2 * y**G, 1),
        ((A * x + B) * y**F, 1),
        (((2 * x + 3) ** 2 + 5) * (x + 4) ** (2 * F) * y**F + 3 * (x + 4) ** (8 * G) * y**G, 1),
        ((y**2 + 1) * x**F * y.diff(x) ** 3, 1),
        ((2 + 3 * x ** (2 * G)) * y**F, None),  # by the projective symmetries
        ((2 - 3 * x ** (2 * G)) * y**F, None),
        ((-2 + 3 * x ** (2 * G)) * y**F, None),
    ],
)
def test_signs_of_the_coefficients(rhs, count):
    ode = y.diff(x, 2) - rhs
    solutions = _second_order_by_five_thirds(ode, y, x)
    assert len(solutions) == count if count else solutions
    for s in solutions:
        assert residual(ode, s, 2)
        assert curve_is_real(ode, (s.parameter, s.x, s.y), x, y, 2, 2000)


@pytest.mark.parametrize(
    ("number", "count"),
    [("2.8.1.8", 6), ("2.4.2.54", 5), ("2.6.2.38", 5), ("2.7.1.34", 3)],
)
def test_all_cases_are_found(number, count):
    """The signs of the coefficients are not known: a curve for each case."""
    assert len(_second_order_by_five_thirds(BY_NUMBER[number].parsed(), y, x)) == count


def test_constants_get_other_names():
    ode = y.diff(x, 2) - (x**2 + C1) * y**F
    for s in _second_order_by_five_thirds(ode, y, x):
        # not 3: then one of the curves is not real anywhere
        X, Y = (e.subs(C1, -3) for e in (s.x, s.y))
        assert residual(ode.subs(C1, -3), ParametricSolution(s.parameter, X, Y), 2)


@pytest.mark.parametrize(
    "rhs",
    [
        A * w0**F,  # autonomous
        A * w0**F + B * w0**G,
        (A * x**3 + B) * w0**F,
        (A * x**2 + B) * w0 ** Rational(-4, 3),
        (A + B * x ** Rational(-1, 3)) * w0**F,
        (A + B * x ** Rational(-2, 3)) * w0**F + k * w0**G,
        (A * x + B) * w0**F + k * x * w0**G,
        (A * x + B) * w0**F + w0,
        x * exp(w0) * w0**F,
        Function("f")(x) * w0**F,
        x * w0**F * w1,
        w1**3 * x**F,
        w1**3 + x * w0**F,
        S.Zero,
    ],
)
def test_other_equations(rhs):
    assert five_thirds_curves(rhs, x, w0, w1, (C1, C2)) == []
