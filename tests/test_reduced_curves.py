"""Second-order ODEs with arbitrary functions (#276): arguments constant on
the solutions, and coordinates s(x, y), z(x, y, y') with dz/ds = K(s, z)."""

import pytest
from sympy import Eq, Function, Integral, symbols

from delierium import ParametricSolution, integrate_ode
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
f, g, F = symbols("f g F", cls=Function)
C1, C2 = symbols("C1 C2")
dy, d2y = y.diff(x), y.diff(x, 2)


@pytest.mark.parametrize(
    "number",
    [
        # y' and y'' eliminated from three arguments
        "2.9.6.43",
        "2.9.6.50",
        "2.9.6.56",
        # an ODE of order three, u = C1 of order two
        "2.9.5.7",
        "2.9.6.37",
        "2.9.6.38",
        "2.9.6.40",
    ],
)
def test_constant_arguments(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert isinstance(solution, Eq)
    assert constants(solution) == {C1, C2}
    assert residual(ode, solution, 2)


@pytest.mark.parametrize(
    "number",
    [
        # autonomous after y = phi(x) u + psi(x)
        "2.9.1.4",
        "2.9.1.21",
        "2.9.1.42",
        "2.9.2.47",
        # z = y'/y, s = x
        "2.9.3.7",
        # y'' = f(y) y'**2 + g(x) y'
        "2.9.3.38",
        # Bernoulli equations in z
        "2.9.4.3",
        "2.9.4.27",
        # z as the parameter
        "2.9.4.38",
        "2.9.4.77",
        # s = y'
        "2.9.4.49",
        # not solved for y''
        "2.9.5.3",
        "2.9.5.4",
        "2.9.5.9",
        "2.9.5.11",
    ],
)
def test_reduced_curves(number):
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    # two where y' is a square root
    assert len(solutions) in (1, 2)
    for solution in solutions:
        assert constants(solution) == {C1, C2}
        assert residual(ode, solution, 2)


def test_clairaut_of_order_two():
    # y' = x y'' + f(y'')
    assert integrate_ode(Eq(dy, x * d2y + f(d2y)), y, x) == [Eq(y, C1 + C2 * x**2 + x * f(2 * C2))]


def test_circles():
    # the center (C1, C2) and the radius of curvature are constant on a circle
    k = (dy**2 + 1) / d2y
    (solution,) = integrate_ode(Eq(F(x - k * dy, y + k), 0), y, x)
    assert solution.lhs.func == F
    assert residual(F(x - k * dy, y + k), solution, 2)


def test_curve():
    (solution,) = integrate_ode(x - f(d2y), y, x)
    p = solution.parameter
    assert isinstance(solution, ParametricSolution)
    assert solution.x == f(p)


def test_names_of_the_ode_are_kept():
    # C1 in the ODE is not a constant of integration
    ode = d2y - C1 * f(y) * dy**2
    (solution,) = integrate_ode(ode, y, x)
    assert len(solution.free_symbols - {x, C1}) == 2
    assert solution.atoms(Integral)
