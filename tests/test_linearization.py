"""Linearization of ODEs by point transformations (#47): the two tests of
Lyakhov, Gerdt, Michels, J. Symb. Comput. 98 (2020)."""

import pytest
from sympy import Function, Symbol, cancel, diff, simplify, symbols

from delierium import is_linearizable, lie_symmetries, linearizing_system

x = Symbol("x")
y = Function("y")(x)
Y = Symbol("y")
phi, psi = Function("phi")(x, Y), Function("psi")(x, Y)

CASES = [
    ("y'' = 0", y.diff(x, 2), True),
    ("u = y**2", y.diff(x, 2) + y.diff(x) ** 2 / y, True),
    ("y'' = y**2", y.diff(x, 2) - y**2, False),
    # Example 13, n = 3: u''' + u = 0 with u = y**2
    ("(y**2)''' + y**2", diff(y**2, x, 3) + y**2, True),
    # Example 10 (Euler 2.50): linearizable only by a nonlocal transformation
    (
        "Euler 2.50",
        y.diff(x, 3) - 6 * y.diff(x, 2) / x**2 + 3 * y.diff(x) ** 2 / x**3 - y.diff(x) ** 3 / 2,
        False,
    ),
    # Example 12 (Tremblay-Turbiner-Winternitz), omega = 1
    ("TTW", y * y.diff(x, 3) + y.diff(x) * (16 * y + 3 * y.diff(x, 2)), True),
]


@pytest.mark.parametrize(
    ("name", "ode", "expected"), CASES, ids=[c[0].replace(" ", "_") for c in CASES]
)
def test_both_tests_agree(name, ode, expected):  # pylint: disable=unused-argument
    assert is_linearizable(ode, y, x) == expected
    assert bool(linearizing_system(ode, y, x)) == expected


def _solves(system, functions):
    """Whether the functions solve the equations and not the inequations."""

    def value(e):
        return simplify(e.subs(functions).doit())

    return all(value(e) == 0 for e in system.equations) and all(
        value(e) != 0 for e in system.inequations
    )


def test_the_transformation_solves_a_system():
    """u = y**2, t = x linearizes y'' + y'**2 / y = 0 to u'' = 0."""
    systems = linearizing_system(y.diff(x, 2) + y.diff(x) ** 2 / y, y, x)
    assert sorted(_solves(s, {phi: Y**2, psi: x}) for s in systems) == [False, True]


def test_tremblay_turbiner_winternitz():
    """Example 12: one system, a0 = 0 (u''' = 0 in Laguerre-Forsyth form)."""
    omega = Symbol("omega")
    ode = y * y.diff(x, 3) + y.diff(x) * (16 * omega**2 * y + 3 * y.diff(x, 2))
    (system,) = linearizing_system(ode, y, x)
    assert Function("a0")(x, Y) in system.equations
    assert diff(psi, x) in system.inequations


def test_parameter_condition():
    """y'' + a y**2 = 0 is linear only for a = 0."""
    a = symbols("a")
    systems = linearizing_system(y.diff(x, 2) + a * y**2, y, x)
    assert systems
    assert all(a in s.equations for s in systems)


def test_arbitrary_function():
    """y'' + F(x) y = 0 is linear for every F: no condition on F but that
    it depends on x alone. (With the derivations by y ranked highest this
    swelled to a 544-term equation of degree 17 and did not finish.)"""
    F = Function("F")
    systems = linearizing_system(y.diff(x, 2) + F(x) * y, y, x)
    assert systems
    for s in systems:
        assert [e for e in s.equations if not e.has(phi, psi)] == [diff(F(x, Y), Y)]


def test_lie_linearizability_conditions():
    """Example 9: y'' + F3 y'**3 + F2 y'**2 + F1 y' + F0 = 0 is linearizable
    iff Lie's two conditions hold (Ibragimov, Thm. 6.5.2); the other system
    is the special case F3 = 0 with psi_x != 0."""
    F = [Function(f"F{k}") for k in range(4)]
    ode = y.diff(x, 2) + sum(F[k](x, y) * y.diff(x) ** k for k in range(4))
    systems = linearizing_system(ode, y, x)
    f0, f1, f2, f3 = (f(x, Y) for f in F)
    lie = [
        3 * diff(f3, x, 2)
        - 2 * diff(f2, x, Y)
        + diff(f1, Y, 2)
        - 3 * f1 * diff(f3, x)
        + 2 * f2 * diff(f2, x)
        - 3 * f3 * diff(f1, x)
        + 3 * f0 * diff(f3, Y)
        + 6 * f3 * diff(f0, Y)
        - f2 * diff(f1, Y),
        diff(f2, x, 2)
        - 2 * diff(f1, x, Y)
        + 3 * diff(f0, Y, 2)
        - 6 * f0 * diff(f3, x)
        + f1 * diff(f2, x)
        - 3 * f3 * diff(f0, x)
        + 3 * f0 * diff(f2, Y)
        + 3 * f2 * diff(f0, Y)
        - 2 * f1 * diff(f1, Y),
    ]
    generic = [
        [e for e in system.equations if not e.has(phi, psi)]
        for system in systems
        if f3 not in system.equations
    ]
    assert len(generic) == 1 and len(generic[0]) == 2
    for condition in lie:
        assert any(cancel(e / condition).is_number for e in generic[0])


def test_first_order():
    assert is_linearizable(y.diff(x) - y**2 - x, y, x)
    with pytest.raises(ValueError, match="order"):
        linearizing_system(y.diff(x) - y**2, y, x)


def test_not_linear_in_the_highest_derivative():
    with pytest.raises(ValueError, match="highest derivative"):
        linearizing_system(y.diff(x, 2) ** 2 - y, y, x)


@pytest.mark.slow
def test_kamke_6_193_completed_by_linearization():
    """#175: (x + y**2) y'' - 2 (x - y**2) y'**3 + (1 + 4 y y') y' = 0: the
    solver finds 4 of 8; the commuting pair (x + y**2, 0), (y (x + y**2), 0)
    linearizes it (t = y, u = log(x + y**2), u'' = 0)."""
    x = Symbol("x")
    y = Function("y")(x)
    ode = (
        (x + y**2) * y.diff(x, 2)
        - (2 * x - 2 * y**2) * y.diff(x) ** 3
        + (4 * y * y.diff(x) + 1) * y.diff(x)
    )
    s = lie_symmetries(ode, y, x)
    generators = s.generators()
    assert s.complete(generators) and all(s.verify(generators))


@pytest.mark.slow
def test_completed_by_the_canonical_form():
    """#175: Hydon Example 4.1, y'' = (3/x - 2 x) y' + 4 y: the solver finds
    (0, y), (0, x**2 - 1), no commuting pair X2 = rho X1; with linearize the
    transformation to v'' = 0 of its canonical form gives all 8."""
    x = Symbol("x")
    y = Function("y")(x)
    s = lie_symmetries(y.diff(x, 2) - (3 / x - 2 * x) * y.diff(x) - 4 * y, y, x)
    assert len(s.generators()) == 2
    generators = s.generators(linearize=True)
    assert s.complete(generators) and all(s.verify(generators))
