"""First-order ODEs with arbitrary functions of x and y (#276): an argument of
the function as the new variable."""

import pytest
from sympy import Eq, Function, Integral, exp, symbols

from delierium import integrate_ode
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
f, g, h = symbols("f g h", cls=Function)


@pytest.mark.parametrize(
    "number",
    [
        # separable: u = x**n y**m, x**n exp(a y), sin(x) sin(y), x**n sinh(y)
        "1.7.1.3",
        "1.7.2.4",
        "1.7.4.16",
        "1.7.2.23",
        # both arguments as variables
        "1.7.1.18",
        # an angle and the radius
        "1.7.1.20",
        "1.7.1.21",
        "1.7.1.24",
        # linear in x, a power of x, exp(a y), log(y)
        "1.7.1.14",
        "1.7.1.16",
        "1.7.2.13",
        "1.7.3.9",
        # x(y) of a Bernoulli equation
        "1.7.1.9",
        # an integrating factor 1, exp(k x + l y)
        "1.7.1.19",
        "1.7.2.15",
    ],
)
def test_handbook(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)


def test_the_formula_is_that_of_the_handbook():
    # 1.7.1.18: int du/(u g(u)) - int dv/(v f(v)), without powers from the substitution
    ode = BY_NUMBER["1.7.1.18"].parsed()
    (solution,) = integrate_ode(ode, y, x)
    r = symbols("r")
    integrands = {i.function.subs(i.variables[0], r) for i in solution.atoms(Integral)}
    assert integrands == {1 / (r * f(r)), 1 / (r * g(r))}


def test_a_general_riccati_equation_stays_unsolved():
    # exp(y) = v: v' = f v**2 + g v + h
    ode = Eq(y.diff(x), f(x) * exp(y) + g(x) + h(x) * exp(-y))
    with pytest.raises(NotImplementedError):
        integrate_ode(ode, y, x)
