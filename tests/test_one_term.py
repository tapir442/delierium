"""Equations that a change of x and y turns into an Emden-Fowler equation with one term
(handbook 2.7.1, 2.7.2, #276)."""

import pytest
from sympy import Eq, Function, Rational, S, exp, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.integration import _second_order_by_one_term
from delierium.ode_classes import curve_is_real
from delierium.one_term import _by_power, _by_projection, one_term
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, B, C1, C2, a, b, c, d, w0, w1 = symbols("A B C1 C2 a b c d w0 w1")
METHODS = [
    "2.7.1.6",  # y = x**q w
    "2.7.2.13",  # the same, x and y exchanged
    "2.7.2.1",  # with a symbolic exponent
    "2.7.1.18",  # a real curve only for -X
    "2.7.1.32",  # a sum with fractional powers
    "2.7.1.39",  # two linear factors
    "2.7.2.40",  # the same, x and y exchanged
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


@pytest.mark.parametrize("number", METHODS)
def test_the_residual_finds_another_equation(number):
    ode = BY_NUMBER[number].parsed()
    solutions = _second_order_by_one_term(ode, y, x)
    assert solutions
    for s in solutions:
        assert not residual(ode + y.diff(x, 2) / 100, s, 2)


@pytest.mark.parametrize(
    ("find", "rhs"),
    [
        (_by_power, (20 * w0 + A / w0**3) / x**2),
        (_by_power, (-Rational(3, 16) * w0 + A * w0**2) / x**2),
        (_by_projection, A * (a * x + b) ** 2 * (c * x + d) ** -7 * w0**2),
        (_by_projection, (A * x**4 + B * x**3) / w0**7),
    ],
)
def test_the_change_of_variables(find, rhs):
    """A curve w(X), not a solution: y'' - rhs is a multiple of w'' - A X**n w**m."""
    form = find(rhs, x, w0)
    K, n, m, _ = form.image
    X = symbols("X")
    values = {A: 2, B: 3, a: 2, b: 5, c: 1, d: 3, X: Rational(13, 10)}
    w2 = symbols("w2")
    w = 2 + (X - values[X]) / 3 + w2 * (X - values[X]) ** 2 / 2
    old_x, old_y = form.back(X, w)
    slope = old_y.diff(X) / old_x.diff(X)
    second = slope.diff(X) / old_x.diff(X)
    at = (second - rhs.subs({x: old_x, w0: old_y})).subs(values)
    solution = (K * X**n * w**m).subs(values)
    assert abs(at.subs(w2, solution).evalf(30)) < 1e-20
    assert abs(at.subs(w2, solution + 1).evalf(30)) > 1e-6


def test_constants_get_other_names():
    ode = y.diff(x, 2) - (C1 * x + 1) / (x * y) ** 2
    (s,) = _second_order_by_one_term(ode, y, x)
    X, Y = (e.subs(C1, 3) for e in (s.x, s.y))
    assert residual(ode.subs(C1, 3), ParametricSolution(s.parameter, X, Y), 2)


@pytest.mark.parametrize("number", ["2.7.1.3", "2.7.1.16", "2.7.2.4"])
def test_two_symmetries_give_relations(number):
    """Solved by the symmetries, in a shorter form."""
    ode = BY_NUMBER[number].parsed()
    assert _second_order_by_one_term(ode, y, x) == []
    assert all(isinstance(s, Eq) for s in integrate_ode(ode, y, x))


@pytest.mark.parametrize(
    "rhs",
    [
        (w0 + x + A / w0) / x**2,
        (-w0 / 4 + A * w0**2) / x**2,  # q = 1/2 twice: a logarithm
        (A * x**2 + B) * w0**2,  # no linear factors
        (A * x + B) / (x**2 * w0**3),  # other exponents
        (A * x + B) * (x + 1) * w0 ** Rational(-5, 3) / x**3,  # three factors
        (A * x + B) * exp(w0),
        Function("f")(x) * w0**2,
        w1**2 * (A * w0 + B) / x**2,
        w1**3 + w0,
        S.Zero,
    ],
)
def test_other_equations(rhs):
    assert one_term(rhs, x, w0, w1) is None
