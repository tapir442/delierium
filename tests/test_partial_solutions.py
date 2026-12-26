"""Partial results of linear ODEs (#276): integrate_ode(..., partial=True)."""

import pytest
from sympy import Eq, Function, S, cos, exp, ode_order, simplify, sin, symbols
from sympy.core.function import AppliedUndef

from delierium import PartialSolution, integrate_ode
from tests.polyanin_zaitsev import equations

x = symbols("x")
y = Function("y")(x)
f = Function("f")(x)
BY_NUMBER = {e.number: e for e in equations()}


def composed(found, trial):
    """Q(M trial) - R."""
    u = found.substitution.lhs
    v = found.substitution.rhs.subs(y, trial).doit()
    return (found.equation.lhs - found.equation.rhs).subs(u, v).doit()


@pytest.mark.parametrize(
    "number, solutions",
    [
        # a polynomial and an arbitrary function
        ("3.1.9.9", 1),
        # exp(a x)
        ("3.1.9.5", 1),
        # exp(-a x**2/2)
        ("3.1.9.11", 1),
        # cos and sin(sqrt(a) x) of the factor free of f
        ("4.1.6.20", 2),
        # x and x**2
        ("4.1.6.22", 2),
        # cosh(x)
        ("4.1.6.13", 1),
        # f(x) = sin(lam x)**n
        ("4.1.5.7", 2),
        # sinh(x), with coth(x)
        ("3.1.8.56", 1),
        ("3.1.4.94", 1),
    ],
)
def test_partial_solution(number, solutions):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert isinstance(found, PartialSolution)
    assert len(found.solutions) == solutions
    u = found.substitution.lhs
    assert isinstance(u, AppliedUndef) and not ode.has(u)
    assert ode_order(found.equation.lhs, u) == order - solutions
    values = {s: S(k + 3) / 2 for k, s in enumerate(sorted(ode.free_symbols - {x}, key=str))}
    values[x] = S(13) / 10

    def number_of(e):
        concrete = e.replace(Function("f"), lambda t: 2 + t**2 + exp(t / 3)).doit()
        return abs(concrete.subs(values).evalf(30))

    for solution in found.solutions:
        assert number_of(ode.subs(y, solution).doit()) < 1e-15
        assert number_of(composed(found, solution)) < 1e-15
    trial = sin(6 * x / 5) + exp(x / 3)
    lead = ode.expand().coeff(y.diff(x, order))
    assert number_of(composed(found, trial) - (ode / lead).subs(y, trial).doit()) < 1e-15


def test_right_hand_side():
    """R stays in the remaining equation, and its solution leads back."""
    ode = Eq(y.diff(x, 3) + f * (x * y.diff(x) - y), x)
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert found.solutions == (x,)
    assert found.equation.rhs == x
    trial = x**3 + cos(x)
    left = (ode.lhs - ode.rhs).subs(y, trial).doit()
    assert simplify(composed(found, trial) - left) == 0


def test_name_of_the_new_function():
    u = Function("u")(x)
    (found,) = integrate_ode(y.diff(x, 3) + u * (x * y.diff(x) - y), y, x, partial=True)
    assert found.substitution.lhs == Function("u1")(x)


@pytest.mark.parametrize(
    "ode",
    [
        # all solutions known; none known (Airy functions squared); not linear
        y.diff(x, 3) - y.diff(x),
        y.diff(x, 3) - 4 * x * y.diff(x) - 2 * y,
        y.diff(x, 2) - y.diff(x) ** 2 / y,
    ],
)
def test_general_solution(ode):
    assert integrate_ode(ode, y, x, partial=True) == integrate_ode(ode, y, x)


def test_remaining_equation_solved():
    """y^(3) + x y' - y = 0: y = x, and u = y' - y/x by integrate_ode."""
    ode = y.diff(x, 3) + x * y.diff(x) - y
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert found.solutions == (x,)
    (general,) = integrate_ode(found.equation, found.substitution.lhs, x)
    assert len(general.rhs.free_symbols - {x}) == 2


def test_without_partial():
    ode = y.diff(x, 3) + f * (x * y.diff(x) - y)
    with pytest.raises(NotImplementedError):
        integrate_ode(ode, y, x)


def test_not_with_generators():
    with pytest.raises(ValueError, match="generators"):
        integrate_ode(y.diff(x, 3) - f * y, y, x, [(0, symbols("y"))], partial=True)


@pytest.mark.parametrize(
    "number",
    [
        # z = 1; with f(x) = sin(x) in the coefficients; x (order 4)
        "3.1.9.25",
        "4.1.6.9",
        "4.1.5.12",
        # exp(int f dx), exp(-int f dx), exp(-a x)
        "3.1.9.108",
        "3.1.9.28",
        "3.1.9.29",
    ],
)
def test_integrating_factor(number):
    """No solution known, the adjoint equation has one, z: M y = u with C1 in
    u; (M y - u)/(du/dC1) = Phi - C1, and dPhi/dx = z p ode for each y."""
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert found.solutions == ()
    assert found.substitution is None
    assert ode_order(found.equation.lhs, y) == order - 1
    C1 = symbols("C1")
    assert found.equation.rhs.has(C1)
    phi = (found.equation.lhs - found.equation.rhs.subs(C1, 0)) / found.equation.rhs.diff(C1)
    values = {s: S(k + 3) / 2 for k, s in enumerate(sorted(ode.free_symbols - {x}, key=str))}
    values[x] = S(13) / 10

    def ratio(trial):
        # f(x), g(x): integrals of them only as derivatives, evaluated by doit
        quotient = phi.diff(x).subs(y, trial).doit() / ode.subs(y, trial).doit()
        concrete = quotient.replace(lambda e: isinstance(e, AppliedUndef), lambda e: 2 + e.args[0])
        return concrete.doit().subs(values).evalf(30)

    first = ratio(sin(6 * x / 5) + exp(x / 3))
    assert first != 0
    assert abs(ratio(cos(x) + x**4) / first - 1) < 1e-15


@pytest.mark.parametrize(
    "number",
    [
        # integrating factors 1 and x: the first-order equation that remains is solved
        "3.1.9.105",
        # solutions g and x g: sinh(lam x), sin(lam x); integrate does not end on the third
        "3.1.4.98",
        "3.1.6.127",
    ],
)
def test_general_solution_from_two(number):
    ode = BY_NUMBER[number].parsed()
    (found,) = integrate_ode(ode, y, x)
    assert found.rhs.free_symbols - ode.free_symbols == set(symbols("C1:4"))
