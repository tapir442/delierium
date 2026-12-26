"""First-order ODEs with arbitrary functions of y' (#276): coordinates on the
surface E(x, y, y') = 0."""

from dataclasses import replace

import pytest
from sympy import Derivative, Eq, Function, Integral, exp, log, symbols

from delierium import ParametricSolution, back_transform, integrate_ode
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
f, g, F = symbols("f g F", cls=Function)
C1, p = symbols("C1 p")
dy = y.diff(x)


@pytest.mark.parametrize(
    "number",
    [
        # polar coordinates: the radius, the angle as the parameter
        "1.8.1.3",
        "1.8.1.4",
        "1.8.1.5",
        "1.8.1.6",
        # x or y a function of y', Lagrange
        "1.8.1.7",
        "1.8.1.11",
        # a base of a power, a partner of x y' + y
        "1.8.1.19",
        "1.8.1.25",
        # an argument constant on the solutions
        "1.8.1.26",
        "1.8.1.52",
        # two first integrals
        "1.8.1.42",
        "1.8.1.49",
        "1.8.1.75",
        # y'**2 - y**2, y'**2 + y**2, y' cos(x) + y sin(x)
        "1.8.1.37",
        "1.8.1.56",
        "1.8.1.59",
        "1.8.1.63",
        "1.8.1.65",
    ],
)
def test_handbook(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)


def test_clairaut():
    assert integrate_ode(Eq(y, x * dy + f(dy)), y, x) == [Eq(y, C1 * x + f(C1))]


def test_the_parameter_does_not_hide_a_symbol():
    (solution,) = integrate_ode(Eq(y, f(dy) + p), y, x)
    assert solution.parameter != p
    assert solution.y == f(solution.parameter) + p


@pytest.mark.parametrize("number", ["1.8.1.21", "1.8.1.57", "1.8.1.62", "1.8.1.66", "1.8.1.73"])
def test_two_parameters_with_a_relation(number):
    # ds/dt = A(s) B(t) with arbitrary functions in A: int ds/A is not solved for s
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert constants(solution.relation) == {C1}
    assert residual(ode, solution, 1)
    wrong = Eq(solution.relation.lhs + solution.parameter, C1)
    assert not residual(ode, replace(solution, relation=wrong), 1)


def test_a_relation_is_kept_by_back_transform():
    v = Function("v")(symbols("u"))
    q = symbols("q")
    curve = ParametricSolution(p, p, q, q, Eq(p - q, C1))
    (back,) = back_transform(curve, (y, x), y, v)
    assert back == ParametricSolution(p, q, p, q, Eq(p - q, C1))


@pytest.mark.parametrize(
    "ode, right, wrong",
    [
        (x * dy + f(dy) - y, Eq(y, C1 * x + f(C1)), Eq(y, C1 * x + 2 * f(C1))),
        (
            F(x * dy, y - x * dy * log(x)),
            Eq(F(C1, y - C1 * log(x)), 0),
            Eq(F(C1, y - 2 * C1 * log(x)), 0),
        ),
        (
            f(dy) - x,
            ParametricSolution(p, f(p), C1 + Integral(p * Derivative(f(p), p), p)),
            ParametricSolution(p, f(p), C1 + Integral(Derivative(f(p), p), p)),
        ),
        (
            f(dy) - y,
            ParametricSolution(p, C1 + Integral(Derivative(f(p), p) / p, p), f(p)),
            ParametricSolution(p, C1 + Integral(Derivative(f(p), p) / p, p), f(p) * exp(p)),
        ),
    ],
)
def test_the_residual_finds_wrong_solutions(ode, right, wrong):
    assert residual(ode, right, 1)
    assert not residual(ode, wrong, 1)
