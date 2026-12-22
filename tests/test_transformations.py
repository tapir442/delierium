"""Point transformations of an ODE and back transformation of its solutions (#192)."""

import pytest
from sympy import Function, Symbol, log, simplify, sqrt

from delierium import ParametricSolution, back_transform, integrate_ode, transform_ode

x, u = Symbol("x"), Symbol("u")
y, v = Function("y")(x), Function("v")(u)
ys = Symbol("y")


def _residual(ode, solution):
    return simplify(ode.subs(y, solution.rhs).doit())


@pytest.mark.parametrize(
    ("ode", "transformation"),
    [
        # Euler's equation in the canonical coordinates of the scaling: v'' = 0
        (x**2 * y.diff(x, 2) - x * y.diff(x) + y, (log(x), y / x)),
        # the same with the symbol y in the transformation
        (x**2 * y.diff(x, 2) - x * y.diff(x) + y, (log(x), ys / x)),
        # Bernoulli, linear in v = 1/y
        (y.diff(x) - y - x * y**2, (x, 1 / y)),
        # y'' = 0 with x and y exchanged: v'' = 0 again
        (y.diff(x, 2), (y, x)),
    ],
)
def test_round_trip(ode, transformation):
    new = transform_ode(ode, y, transformation, v)
    solutions = back_transform(integrate_ode(new, v, u), transformation, y, v)
    assert solutions
    for s in solutions:
        assert s.lhs == y
        assert _residual(ode, s) == 0


def test_parametric():
    p = Symbol("p")
    curve = ParametricSolution(p, p, p**2)
    assert back_transform(curve, (sqrt(y), x), y, v) == [ParametricSolution(p, p**2, p**2)]


def test_not_solved():
    with pytest.raises(NotImplementedError):
        transform_ode(y.diff(x, 2), y, (x * y + x**5 * y**5 + y**7, x), v)
