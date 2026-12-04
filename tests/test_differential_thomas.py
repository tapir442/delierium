"""Differential Thomas decomposition (#58 stage 3): the examples of
Bächler, Gerdt, Lange-Hegermann, Robertz, J. Symb. Comput. 47 (2012),
section 3."""

import pytest
from sympy import Function, expand, symbols

from delierium import differential_thomas as dt
from delierium import differential_thomas_decomposition

x, t, y = symbols("x t y")


def _sets(systems):
    return [({expand(e) for e in s.equations}, {expand(e) for e in s.inequations}) for s in systems]


def test_burgers_linear_in_x():
    """Examples 3.1 and 3.4: u_xt is a consequence, one simple system."""
    u = Function("u")(x, t)
    burgers = u.diff(t) + u * u.diff(x)
    assert _sets(differential_thomas_decomposition([burgers, u.diff(x, 2)], functions=[u])) == [
        ({u.diff(x, 2), burgers}, set())
    ]


def test_order_bound_is_raised(monkeypatch):
    """A prolongation beyond the jets restarts with more of them."""
    monkeypatch.setattr(dt, "_SLACK", 0)
    test_burgers_linear_in_x()


def test_cole_hopf_orderly():
    """Example 3.8: heat equation and eta zeta = eta_x, eta != 0, with
    zeta_x > eta_t."""
    eta, zeta = Function("eta")(x, t), Function("zeta")(x, t)
    heat = eta.diff(t) + eta.diff(x, 2)
    systems = differential_thomas_decomposition(
        [heat, eta * zeta - eta.diff(x)], [eta], functions=[zeta, eta]
    )
    assert _sets(systems) == [
        (
            {eta.diff(x) - eta * zeta, eta * zeta.diff(x) + eta.diff(t) + eta * zeta**2},
            {eta},
        )
    ]


def test_cole_hopf_elimination():
    """Example 3.8, eta >> zeta: Burgers' equation is the only condition on
    zeta, so the Cole-Hopf transformation is surjective."""
    eta, zeta = Function("eta")(x, t), Function("zeta")(x, t)
    heat = eta.diff(t) + eta.diff(x, 2)
    burgers = zeta.diff(t) + zeta.diff(x, 2) + 2 * zeta.diff(x) * zeta
    systems = differential_thomas_decomposition(
        [heat, burgers, eta * zeta - eta.diff(x)],
        [eta],
        functions=[eta, zeta],
        ranking="elimination",
    )
    assert _sets(systems) == [
        (
            {
                eta.diff(x) - eta * zeta,
                eta * zeta.diff(x) + eta.diff(t) + eta * zeta**2,
                burgers,
            },
            {eta},
        )
    ]


def test_fokker_planck():
    """Example 3.9: x as a function X with X_x = 1, X_t = 0, X >> u."""
    X, u = Function("X")(x, t), Function("u")(x, t)
    fokker_planck = u.diff(t) - u.diff(x, 2) - X * u.diff(x) - u
    systems = differential_thomas_decomposition(
        [fokker_planck, X.diff(x) - 1, X.diff(t)], functions=[X, u], ranking="elimination"
    )
    ux, uxx, ut, uxt = u.diff(x), u.diff(x, 2), u.diff(t), u.diff(x, t)
    first = ux * (-u.diff(x, 3) + uxt - 2 * ux) - uxx * (ut - uxx - u)
    second = ux * (-u.diff(x, 2, t) + u.diff(t, 2) - ut) - uxt * (ut - uxx - u)
    assert _sets(systems) == [
        ({expand(-fokker_planck), expand(-first), expand(-second)}, {ux}),
        ({X.diff(t), X.diff(x) - 1, ut - u, ux}, set()),
    ]


def test_submanifold():
    """Example 3.10 without factorization, Y > X: u arbitrary on x y = 1."""
    X, Y, u = Function("X")(x, y), Function("Y")(x, y), Function("u")(x, y)
    systems = differential_thomas_decomposition(
        [
            X.diff(x) * (X.diff(x) - 1),
            X.diff(y),
            Y.diff(y) * (Y.diff(y) - 1),
            Y.diff(x),
            (X * Y - 1) * u,
        ],
        functions=[u, Y, X],
        ranking="elimination",
        factorize=False,
    )
    xx, yy = expand(X.diff(x) * (X.diff(x) - 1)), expand(Y.diff(y) * (Y.diff(y) - 1))
    assert _sets(systems) == [
        ({X * Y - 1, X.diff(x), X.diff(y)}, {X}),
        ({u, yy, Y.diff(x), X}, set()),
        ({u, yy, Y.diff(x), X.diff(y), xx}, {X * Y - 1, X}),
    ]


def test_inconsistent():
    """u_x = 0, u_y = x: u_xy = 0 and 1."""
    u = Function("u")(x, y)
    assert differential_thomas_decomposition([u.diff(x), u.diff(y) - x], functions=[u]) == []


def test_ode_system():
    """y'**2 = y, y' y'' = y: y'' = 1/2 where y' != 0, then 4 y**2 = y and
    y' = 0; only y = 0 is left."""
    v = Function("v")(x)
    systems = differential_thomas_decomposition(
        [v.diff(x) ** 2 - v, v.diff(x, 2) * v.diff(x) - v], functions=[v]
    )
    assert _sets(systems) == [({v}, set())]


def test_parameter_splits():
    u, a = Function("u")(x), symbols("a")
    systems = differential_thomas_decomposition(
        [u.diff(x) - a * u, u.diff(x, 2) - u], functions=[u]
    )
    assert _sets(systems) == [
        ({u}, {a**2 - 1}),
        ({u.diff(x) - a * u, a - 1}, set()),
        ({u.diff(x) - a * u, a + 1}, set()),
    ]


def test_independent_variables_are_coefficients():
    """x u = 0 is u = 0: x is not split on."""
    u = Function("u")(x)
    assert _sets(differential_thomas_decomposition([x * u.diff(x)], functions=[u])) == [
        ({u.diff(x)}, set())
    ]


@pytest.mark.parametrize(
    "functions",
    [[], [Function("u")(x), Function("v")(t)], [symbols("u")]],
)
def test_bad_functions(functions):
    with pytest.raises(ValueError):
        differential_thomas_decomposition([x], functions=functions)
