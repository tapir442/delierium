"""Symmetries of first-order ODEs inherited from the differentiated
equation (#158): the examples of Sinkala, Symmetry 15 (2023) 2198."""

import pytest
from sympy import Function, exp, log, symbols

from delierium import inherited_symmetries, verify_symmetries

x, t, a = symbols("x t a")
X, Y, U, V = symbols("x y u v")
y = Function("y")(x)
u, v = Function("u")(t), Function("v")(t)


@pytest.mark.parametrize(
    ("ode", "expected"),
    [
        # Example 3: only X1 = x d/dx + (y + x) d/dy
        (y.diff(x) - (y - x * log(x)) ** 2 / x**2 - log(x), [(X, X + Y)]),
        # Example 7, Bernoulli: both symmetries of the second-order ODE
        (y.diff(x) - y - exp(x) / y, [(1, Y / 2), (exp(X), Y * exp(X))]),
    ],
    ids=["example 3", "example 7"],
)
def test_scalar(ode, expected):
    assert inherited_symmetries(ode, y, x, max_generators=0) == expected


def test_example_5():
    """y' = -(y + 2 x)/x: six of the eight (paper: (37))."""
    ode = y.diff(x) + (y + 2 * x) / x
    generators = inherited_symmetries(ode, y, x, max_generators=0)
    assert len(generators) == 6
    assert all(verify_symmetries(ode, y, x, generators))


def test_system_example_8():
    """Nucci-Leach: d/dt and -t d/dt + u d/du + v d/dv."""
    odes = [u.diff(t) + u**2 - u * v, v.diff(t) + a * u * v + v**2]
    assert inherited_symmetries(odes, [u, v], t) == [(1, 0, 0), (t, -U, -V)]


def test_system_example_9():
    """Linear system: the paper's four and one more, (0, t e^2t, (1 - t)
    e^2t), a solution (the paper's second-order symmetries miss it)."""
    odes = [u.diff(t) - 3 * u - v, v.diff(t) - v + u]
    generators = inherited_symmetries(odes, [u, v], t, max_generators=0)
    assert len(generators) == 5
    assert (0, t * exp(2 * t), (1 - t) * exp(2 * t)) in generators


def test_brackets_add_symmetries():
    """y' = x - y: the brackets of the six inherited ones stay in their span."""
    ode = y.diff(x) - x + y
    assert len(inherited_symmetries(ode, y, x)) == 6


def test_not_first_order():
    with pytest.raises(ValueError, match="first-order"):
        inherited_symmetries(y.diff(x, 2), y, x)
