"""Tests for delierium.symmetries"""

import pytest
from sympy import Function, Rational, Symbol, diff, exp, log, oo, symbols, sympify

from delierium import branch_symmetries, determining_janet_basis, lie_symmetries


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


# branch_symmetries (#72)


def _kamke(name):
    from tests.symmetry_catalog import CATALOG  # pylint: disable=import-outside-toplevel

    entry = next(e for e in CATALOG if e.name == name)
    (x_,), (y_,) = entry.variables()
    return entry.parsed_equations()[0], y_, x_, entry.dimension


def test_branches_of_a_product():
    x = Symbol("x")
    y = Function("y")(x)
    ode = (y.diff(x, 2) - y) * (y.diff(x, 2) + y)
    branches = branch_symmetries(ode, y, x)
    assert [b.kind for b in branches] == ["ode", "ode"]
    assert [b.symmetries.dimension for b in branches] == [8, 8]
    assert lie_symmetries(ode, y, x).dimension == 2


@pytest.mark.parametrize("name", ["Kamke 6.237", "Kamke 6.239", "Kamke 6.243"])
def test_generic_branch_has_the_algebra_of_the_equation(name):
    """Irreducible over the rationals: one generic branch, with the
    algebra lie_symmetries finds by the pseudo-remainder."""
    ode, y, x, dimension = _kamke(name)
    generic = [b for b in branch_symmetries(ode, y, x) if b.kind == "ode"]
    assert len(generic) == 1
    assert generic[0].symmetries.dimension == dimension


def test_kamke_6_243_inequations():
    """The condition the pseudo-remainder assumes silently."""
    ode, y, x, _ = _kamke("Kamke 6.243")
    (generic,) = [b for b in branch_symmetries(ode, y, x) if b.kind == "ode"]
    a, b = symbols("a b")
    assert a**2 * y**2 - b**2 in generic.inequations
    kinds = [br.kind for br in branch_symmetries(ode, y, x)]
    assert (kinds.count("ode"), kinds.count("lower order"), kinds.count("parameters")) == (1, 4, 5)


def test_kamke_6_237_singular_solution_for_one_parameter():
    """y' = x**2 solves a**2 y''**2 - 2 a x y'' + y' = 0 only for a = 1/2:
    the differential decomposition (#58 stage 3) finds the condition."""
    ode, y, x, _ = _kamke("Kamke 6.237")
    a = symbols("a")
    branches = branch_symmetries(ode, y, x)
    assert [b.kind for b in branches] == ["ode", "parameters", "parameters"]
    assert branches[2].equations[1:] == [2 * a - 1]
    singular = branches[2].equations[0]
    assert singular.subs(a, Rational(1, 2)).subs(y, x**3 / 3).doit().expand() == 0


def test_lower_kinds_have_no_symmetries():
    x, a = symbols("x a")
    y = Function("y")(x)
    ode = a**2 * y.diff(x, 2) ** 2 - 2 * a * x * y.diff(x, 2) + y.diff(x)
    for branch in branch_symmetries(ode, y, x):
        assert (branch.symmetries is None) == (branch.kind not in ("ode", "lower order"))


def test_not_polynomial():
    x = Symbol("x")
    y = Function("y")(x)
    with pytest.raises(ValueError, match="not polynomial"):
        branch_symmetries(y.diff(x, 2) - exp(y.diff(x)), y, x)


def test_pde_system_complex_kdv():
    """#21, Baumann 5.6.4: translations, the rotation and a scaling."""
    x, t, a, b = symbols("x t a b")
    u, v = Function("u")(x, t), Function("v")(x, t)
    eqs = [
        u.diff(t) + a * (u**3).diff(x) + b * u.diff(x, 3) + (a * u * v**2).diff(x),
        v.diff(t) + a * (v**3).diff(x) + b * v.diff(x, 3) + (a * v * u**2).diff(x),
    ]
    s = lie_symmetries(eqs, [u, v], [x, t])
    U, V = symbols("u v")
    assert s.dimension == 4
    assert all(s.verify([(0, 0, V, -U), (x / 3, t, -U / 3, -V / 3)]))
    assert not any(s.verify([(t, 0, 0, 0)]))


def test_pde_system_needs_distinct_leaders():
    x, t = symbols("x t")
    u, v = Function("u")(x, t), Function("v")(x, t)
    with pytest.raises(NotImplementedError, match="distinct dependent variables"):
        lie_symmetries([u.diff(x) - v, u.diff(t) - v], [u, v], [x, t])
