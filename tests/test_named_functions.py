"""Second-order ODEs with known functions as special cases of ODEs with
arbitrary functions (#276, Polyanin-Zaitsev 2.2-2.8)."""

import pytest
from sympy import Function, Integral, Rational, exp, log, sinh, sqrt, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.named_functions import with_arbitrary, with_known
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
C1, C2, a, n = symbols("C1 C2 a n")
dy, d2y = y.diff(x), y.diff(x, 2)


@pytest.mark.parametrize(
    "number",
    [
        # f(y) y'**2 + g(x) y'
        "2.8.5.20",
        # autonomous in u = a y + b x
        "2.8.5.5",
        # y'**k as an arbitrary function does not help: the ODE itself
        "2.8.5.24",
        "2.8.3.84",
        # a fractional power of y'
        "2.5.2.50",
        # exp_polar in the quadrature
        "2.6.1.15",
    ],
)
def test_handbook(number):
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for solution in solutions:
        assert constants(solution) == {C1, C2}
        assert residual(ode, solution, 2)


@pytest.mark.parametrize("rhs", [sinh(y) ** n, y**n, exp(y) * log(y)])
def test_both_branches(rhs):
    first, second = integrate_ode(d2y - rhs, y, x)
    assert first.lhs == second.lhs == x
    assert first != second
    for solution in (first, second):
        assert residual(d2y - rhs, solution, 2)


def test_rational_powers_keep_the_symmetries_first():
    solutions = integrate_ode(d2y - dy**2 / y, y, x)
    assert [s.has(Integral) for s in solutions] == [False]


def test_same_function_with_another_factor():
    X, Y, P = symbols("X Y P", positive=True)
    general, known = with_arbitrary(sinh(Y) * P + a * sinh(Y) / X, (X, Y, P))
    assert len(known) == 1
    assert with_known(general, known) == sinh(Y) * P + a * sinh(Y) / X


def test_rational_powers_as_functions():
    X, Y, P = symbols("X Y P", positive=True)
    second = sqrt(X) * P + Y ** Rational(-5, 3)
    assert with_arbitrary(second, (X, Y, P)) == (second, {})
    general, known = with_arbitrary(second, (X, Y, P), powers=True)
    assert len(known) == 2
    assert with_known(general, known) == second


def test_wrong_equation_is_rejected():
    ode, other = d2y - sinh(y) ** n * dy**2, d2y - 2 * sinh(y) ** n * dy**2
    (solution,) = integrate_ode(ode, y, x)
    assert residual(ode, solution, 2)
    with pytest.raises(AssertionError):
        residual(other, solution, 2)


def test_parameter_name():
    p = symbols("p")
    ode = d2y - p * x * dy ** Rational(7, 4)
    (curve, *_) = integrate_ode(ode, y, x)
    assert isinstance(curve, ParametricSolution)
    assert curve.parameter != p


def test_dependent_name_of_a_known_function():
    z = Function("_f0")(x)
    (solution, *_) = integrate_ode(z.diff(x, 2) - log(z) ** n, z, x)
    assert solution.has(z)
    assert solution.has(log)
