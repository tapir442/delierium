"""Linearization of ODEs by point transformations (#47): the two tests of
Lyakhov, Gerdt, Michels, J. Symb. Comput. 98 (2020)."""

import pytest
from sympy import Function, Symbol, diff, simplify, symbols

from delierium import is_linearizable, linearizing_system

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
    assert [_solves(s, {phi: Y**2, psi: x}) for s in systems] == [True, False]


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


@pytest.mark.xfail(
    run=False,
    reason="expression swell: reducing the linearizing system gives a 544-term equation "
    "of degree 17 whose discriminant does not finish (#47)",
)
def test_arbitrary_function():
    """y'' + F(x) y = 0 is linear for every F: the systems leave F free."""
    F = Function("F")
    systems = linearizing_system(y.diff(x, 2) + F(x) * y, y, x)
    assert systems
    assert any(not any(e.has(F) and not e.has(phi, psi) for e in s.equations) for s in systems)


def test_first_order():
    assert is_linearizable(y.diff(x) - y**2 - x, y, x)
    with pytest.raises(ValueError, match="order"):
        linearizing_system(y.diff(x) - y**2, y, x)


def test_not_linear_in_the_highest_derivative():
    with pytest.raises(ValueError, match="highest derivative"):
        linearizing_system(y.diff(x, 2) ** 2 - y, y, x)
