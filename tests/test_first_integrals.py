"""First integrals of nonlinear ODEs of order 3 and more by integrating factors
(#276, Polyanin-Zaitsev 3.4, 3.5, 4.2, 5.2)."""

import random
from pathlib import Path

import pytest
from sympy import Add, Dummy, Eq, Expr, Function, N, Rational, S, Symbol, ode_order

from delierium import PartialSolution, integrate_ode
from delierium.first_integrals import _values
from delierium.integration import _by_power
from delierium.lower_equations import _integral_chain
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
INTEGRATED = (Path(__file__).parent / "polyanin_zaitsev" / "integrated.txt").read_text().split()
INTEGRATED_AT_ORDER = (
    (Path(__file__).parent / "polyanin_zaitsev" / "integrated_at_order.txt").read_text().split()
)
QUICK = {"3.4.1.45", "3.5.3.16", "4.2.1.43"}


def follows(ode: Expr | Eq, found: Eq, tries: int = 30) -> bool:
    """The ODE holds where found: G(x, y, ..., y^(m), C1, ...) = Ck holds.
    G and its derivatives are linear in their highest derivative of y; with
    y, ..., y^(m-1) and C1, ... at random points they give y^(m), ..., y^(n)."""
    n = ode_order(ode, y)
    m = ode_order(found.lhs, y)
    jet = [Dummy(f"y{k}", positive=True) for k in range(n + 1)]

    def in_jet(e: Expr) -> Expr:
        for k in range(n, 0, -1):
            e = e.subs(y.diff(x, k), jet[k])
        return e.subs(y, jet[0])

    levels = [in_jet(found.lhs - found.rhs)]
    for _ in range(n - m):
        last = levels[-1]
        levels.append(last.diff(x) + sum(last.diff(jet[k]) * jet[k + 1] for k in range(n)))
    # the same functions, and values for the integrals, in all of them
    # integrals stay: integrate raises TypeError on log(sin(lam*x)) (5.2.5.37)
    levels = [level.doit(integrals=False) for level in levels]
    equation, *levels = _values([in_jet(S(ode)), *levels])
    G = levels[0]
    rng = random.Random(4)
    names = set().union(*(e.free_symbols for e in (equation, *levels)))
    variables = sorted(names - set(jet[m:]), key=str)
    checked = 0
    for _ in range(tries):
        point = {v: Rational(rng.randint(31, 169), 100) for v in variables}
        # G = 0 at a chosen y^(m), by the constant
        point[jet[m]] = Rational(rng.randint(31, 169), 100)
        last = found.rhs
        point[last] = N((found.rhs + G).subs(last, 0).subs(point), 40) if G.has(last) else S.One
        if point[last].free_symbols or abs(G.subs(point).evalf(40)) > 1e-20:
            continue
        for k, level in enumerate(levels[1:], start=m + 1):
            value = level.subs(point)
            point[jet[k]] = N(-value.subs(jet[k], 0) / value.diff(jet[k]), 40)
        terms = [N(t.subs(point), 30) for t in Add.make_args(equation.expand())]
        if any(t.has(S.NaN, S.ComplexInfinity) or t.free_symbols for t in terms):
            continue
        if abs(sum(terms)) > 1e-12 * sum(abs(t) for t in terms):
            return False
        checked += 1
        if checked == 3:
            return True
    return False


@pytest.mark.parametrize(
    "number", [n if n in QUICK else pytest.param(n, marks=pytest.mark.slow) for n in INTEGRATED]
)
def test_handbook(number):
    check_integrals(BY_NUMBER[number].parsed())


@pytest.mark.slow
@pytest.mark.parametrize("number", INTEGRATED_AT_ORDER)
def test_handbook_at_order(number):
    """Equations of symbolic order at order 5 or 6."""
    check_integrals(BY_NUMBER[number].at_order())


def check_integrals(ode: Expr) -> None:
    chain = _integral_chain(ode, y, x)
    assert chain
    for k, found in enumerate(chain, start=1):
        assert found.rhs == Symbol(f"C{k}")
        assert ode_order(found.lhs, y) <= ode_order(ode, y) - k
        assert follows(ode, found)


def test_wrong_integral_is_rejected():
    ode = BY_NUMBER["4.2.6.36"].parsed()
    *_, last = _integral_chain(ode, y, x)
    assert follows(ode, last)
    assert not follows(ode, Eq(last.lhs + y / 50, last.rhs))


@pytest.mark.parametrize(
    "number",
    [
        # quadratures twice, y**(m + 1) as the new function
        "3.5.3.23",
        "3.4.3.12",
    ],
)
def test_solved(number):
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == 3
        assert residual(ode, solution, 3)


def test_partial():
    # one order less in new variables for x -> x + c, y -> c y; two first integrals
    first, second = y.diff(x), y.diff(x, 2)
    (found,) = integrate_ode(y * y.diff(x, 4) - second**2 - x, y, x, partial=True)
    assert isinstance(found, PartialSolution)
    assert found.substitution is None
    assert ode_order(found.equation.lhs, y) == 2
    # constants of the ODE keep their names
    C1 = Symbol("C1")
    (found,) = _integral_chain(y * y.diff(x, 3) - first * second - C1 * y**2 / x, y, x)
    assert found.rhs != C1


def test_integrate_raises_type_error():
    """SymPy compares zoo with 0 on b cot(lam x) + c."""
    (found,) = integrate_ode(BY_NUMBER["5.2.5.37"].parsed(), y, x, partial=True)
    assert ode_order(found.equation.lhs, y) == 3


@pytest.mark.slow
@pytest.mark.parametrize("number, solved", [("5.2.1.4", True), ("5.2.1.6", False)])
def test_exact_without_symmetry_search(number, solved, monkeypatch):
    """The search for symmetries of the first integral took minutes."""

    def search(*_):
        raise AssertionError("search for symmetries")

    monkeypatch.setattr("delierium.integration._by_symmetries", search)
    found = integrate_ode(BY_NUMBER[number].parsed(), y, x, partial=True)
    if solved:
        # by an integral quadratic in y' of the equation that remains (#155); the
        # residual takes minutes
        assert [len(constants(s)) for s in found] == [5, 5]
    else:
        assert ode_order(found[0].equation.lhs, y) < 5


@pytest.mark.slow
def test_linear_equation_that_remains():
    """1/A**2 for A = y + f(x) leaves a linear equation; the constants of the
    chain also occur in integrals (K1 was left there)."""
    ode = BY_NUMBER["5.2.6.67"].at_order()
    (solution,) = integrate_ode(ode, y, x)
    assert {str(c) for c in solution.free_symbols} == {"C1", "C2", "C3", "C4", "C5", "a", "x"}
    assert residual(ode, solution, 5)


def test_symbolic_order():
    for partial in (False, True):
        with pytest.raises(NotImplementedError, match="symbolic order"):
            integrate_ode(BY_NUMBER["5.2.6.8"].parsed(), y, x, partial=partial)


def test_no_first_integral():
    F = Function("F")
    assert _integral_chain(y.diff(x, 3) - F(x, y), y, x) == []
    # linear, or of order 2: other methods
    assert _integral_chain(y.diff(x, 3) - y, y, x) == []
    assert _integral_chain(y.diff(x, 2) - y**2, y, x) == []
    assert _by_power(y * y.diff(x, 3) - x, y, x) == []
