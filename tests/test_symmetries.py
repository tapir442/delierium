"""Tests for delierium.symmetries"""

import pytest
from sympy import Function, diff, exp, log, oo, symbols, sympify

from delierium import determining_janet_basis, lie_symmetries


def test_ode_with_a_finite_algebra():
    """u'' + u'/x - e^u = 0 (Baumann, 4.3.3): two symmetries, l2,1."""
    x, u_ = symbols("x u")
    u = Function("u")(x)
    s = lie_symmetries(diff(u, x, 2) + diff(u, x) / x - exp(u), u, x)
    assert s.dimension == 2 and s.is_finite
    assert s.coordinates == [x, u_]
    assert s.algebra.dimension == 2
    assert s.algebra.type().name == "l2,1"
    generators = [(-x / 2, 1), (-x / 2 * (log(x) - 1), log(x))]
    assert all(s.verify(generators))


def test_same_as_determining_janet_basis():
    x, t = symbols("x t")
    u = Function("u")(x, t)
    burgers = diff(u, t) + u * diff(u, x) - diff(u, x, 2)
    s = lie_symmetries(burgers, u, [x, t])
    assert s.dimension == determining_janet_basis(burgers, u, [x, t]).rank() == 5
    assert len(s.infinitesimals) == 3


def test_infinite_algebra():
    x, t = symbols("x t")
    u = Function("u")(x, t)
    s = lie_symmetries(diff(u, t) - diff(u, x, 2), u, [x, t])
    assert s.dimension == oo and not s.is_finite
    with pytest.raises(ValueError):
        _ = s.algebra


def test_assumptions_and_parameters():
    """u'' = a u'^2 / u: the initial and the parameter cases."""
    x, a = symbols("x a")
    u = Function("u")(x)
    s = lie_symmetries(diff(u, x, 2) - a * diff(u, x) ** 2 / u, u, x)
    assert s.dimension == 8
    assert isinstance(s.assumptions, list)
    assert isinstance(s.parameter_conditions, list)


def boltzmann_diffusion(k, u, x):
    """2 (k u')' + x u' for the diffusivity k, an expression in u (Bluman, Reid)."""
    return 2 * diff(k * diff(u, x), x) + x * diff(u, x)


@pytest.mark.parametrize(
    "k, expected",
    [("K(u)", 0), ("1", 8), ("exp(u)", 1), ("u**n", 1), ("u**(-2)", 1), ("1/(u**2 + 1)", 0)],
)
def test_boltzmann_diffusivities(k, expected):
    """The Boltzmann-reduced nonlinear diffusion equation for an arbitrary K
    (the generic case, #17) and concrete diffusivities (delierium's results)."""
    x = symbols("x")
    u = Function("u")(x)
    k = sympify(k, locals={"u": u, "K": Function("K"), "n": symbols("n")})
    assert lie_symmetries(boltzmann_diffusion(k, u, x), u, x).dimension == expected
