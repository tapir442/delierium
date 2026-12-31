"""First integrals quadratic in y' (#155)."""

import pytest
from sympy import Eq, Function, Integral, Rational, expand, sin, symbols

from delierium import integrate_ode
from delierium.integration import _by_quadratic_integral
from delierium.quadratic_integrals import quadratic_integral, x_of_y
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
X, Y, p, q = JET = symbols("x y p q", positive=True)
A, B, n = symbols("A B n", positive=True)


@pytest.mark.parametrize(
    "second",
    [
        A * Y**2 / X**5,
        A * sin(Y + B * X) ** n + 2,
        Rational(-6, 25) * Y / X**2 + B * Y**2 / X**3,
        p + A * Y**2 - Rational(9, 625) / A,
    ],
)
def test_conditions(second):
    """A' = by_x A and C' from the basis give D(A p**2 + A b p + C) = 0."""
    found = quadratic_integral(second, JET)
    assert found is not None
    b0, b1 = second.subs(p, 0), second.coeff(p)
    # p**3: A_y = 0 (no y'**2), p**2, p, and C_x from C_xy = C_yx
    assert expand(found.by_x + found.b.diff(Y) + 2 * b1) == 0
    c_y = found.b.diff(X) + found.b * found.by_x + b1 * found.b + 2 * b0 + found.c_y
    assert c_y.simplify() == 0
    c_x = -b0 * found.b
    assert (c_x.diff(Y) - found.c_y.diff(X) - found.by_x * found.c_y).simplify() == 0


def test_no_single_integral():
    f = Function("f")
    # none; three (y'' = 0 has six); an ODE not quadratic in y'
    for second in (Y**2 + X, X * Y + Y ** (-3), p**3 * Y, f(X * p)):
        assert quadratic_integral(second, JET) is None


def test_exchanged_twice():
    second = A * X * p**3 + Y * p**2 + p
    back, jet = x_of_y(*x_of_y(second, JET))
    assert jet == JET and expand(back - second) == 0


@pytest.mark.parametrize("number", ["2.4.2.12", "2.6.2.58", "2.2.1.10", "2.8.5.6", "2.8.6.4"])
def test_solutions(number):
    """Both signs of the root, by the residual of the ODE; 2.6.2.58 is cubic in y'."""
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert len(solutions) == 2
    for s in solutions:
        assert isinstance(s, Eq) and len(constants(s)) == 2
        assert residual(ode, s, 2)


def test_energy_only_on_request():
    """y'' = y**2 has the symmetry d/dx: not before the symmetries."""
    ode = y.diff(x, 2) - y**2
    assert _by_quadratic_integral(ode, y, x) == []
    solutions = _by_quadratic_integral(ode, y, x, energy=True)
    assert len(solutions) == 2 and all(residual(ode, s, 2) for s in solutions)
    assert solutions[0].lhs.has(Integral)
