"""Equations y'' = A x**n y**m y'**l (y + k x y') (handbook 2.6.3, #276)."""

import pytest
from sympy import Function, Rational, S, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.emden_fowler import emden_fowler_slope_curves
from delierium.integration import _second_order_by_linear_factor
from delierium.legendre import _MAPS, LegendreForm
from delierium.linear_factor import _root, linear_factor
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, C1, C2, m, t = symbols("A C1 C2 m t")
METHODS = [
    "2.6.3.7",  # Legendre's transformation
    "2.6.3.35",  # homogeneous, both signs
    "2.6.3.19",  # Riccati equation, elementary
    "2.6.3.39",  # Riccati equation, Bessel functions
    "2.6.3.57",  # Abel's equation, M = 1/2
    "2.6.3.56",  # M = -1, exchanged
    "2.6.3.64",  # l = -1, exchanged
    "2.6.3.73",  # separated
    "2.6.3.84",  # Lambert's function
    "2.6.3.11",  # linear equation
    "2.6.3.71",  # the same in 1/x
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


@pytest.mark.parametrize("number", METHODS)
def test_the_residual_finds_another_equation(number):
    ode = BY_NUMBER[number].parsed()
    for s in _second_order_by_linear_factor(ode, y, x):
        assert not residual(ode + y.diff(x, 2) / 100, s, 2)


def test_constants_get_other_names():
    ode = y.diff(x, 2) - C1 * (y - 2 * x * y.diff(x)) / y**2
    (s,) = _second_order_by_linear_factor(ode, y, x)
    X, Y = (e.subs(C1, 3) for e in (s.x, s.y))
    assert residual(ode.subs(C1, 3), ParametricSolution(s.parameter, X, Y), 2)


@pytest.mark.parametrize("name", sorted(_MAPS))
def test_each_step_back(name):
    """y'' of the contact curve mapped back is the right side before the step."""
    before = LegendreForm(A, S(2), S(3), S(4), S.One)
    after = _MAPS[name][0](before)
    X, Y, P = symbols("X Y P", positive=True)

    def right(form, point):
        u, v, p = point
        return form.A * u**form.a * v**form.b * p**form.l * (v - u * p) ** form.s

    back = _MAPS[name][1](X, Y, P)
    second = right(after, (X, Y, P))
    along = [e.diff(X) + P * e.diff(Y) + second * e.diff(P) for e in back]
    values = {X: Rational(6, 5), Y: Rational(7, 5), P: Rational(8, 5), A: 2}
    assert abs((along[1] / along[0] - back[2]).subs(values).evalf(30)) < 1e-20
    assert abs((along[2] / along[0] - right(before, back)).subs(values).evalf(30)) < 1e-20


def test_slope_of_the_emden_fowler_curves():
    """With a power of C1 from the scaling in x and y."""
    p = (A, S(2), Rational(-5, 3), S.Zero)
    curves = emden_fowler_slope_curves(p, None, (C1, C2))
    assert curves
    for parameter, X, Y, slope in curves:
        values = {A: Rational(-1, 5), C1: 2, C2: 1, parameter: Rational(1, 3)}
        difference = (Y.diff(parameter) / X.diff(parameter) - slope).subs(values).evalf(30)
        assert abs(difference) < 1e-20


def test_root_of_a_table_curve():
    X = (t**2 - 3) / t
    assert (_root(X, S(12)) ** 2 - X**2 - 12).expand() == 0


def test_coefficient_of_several_terms():
    w0, w1 = symbols("w0 w1")
    form = linear_factor(A * w1 * (w0 + (m + 1) * x * w1), x, w0, w1)
    assert (form.A, form.k) == (A, m + 1)


@pytest.mark.parametrize(
    "rhs",
    [
        A * (y - x * y.diff(x)),  # left to the symmetries: autonomous in x = 1/t
        A * (x * y.diff(x) - y) * y / x**3,  # rational homogeneous
        A * (y + x * y.diff(x) ** 2),
        A * (y + x * y.diff(x)) + x,
        A * y * (y + x * y.diff(x)),  # no method
        Function("f")(y) * (y + x * y.diff(x)),
    ],
)
def test_other_equations(rhs):
    assert _second_order_by_linear_factor(y.diff(x, 2) - rhs, y, x) == []
