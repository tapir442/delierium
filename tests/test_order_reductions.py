"""Nonlinear ODEs of order 3 and more reduced by one order (#276,
Polyanin-Zaitsev 3.2-3.5, 4.2, 5.2)."""

import random
from dataclasses import replace
from pathlib import Path

import pytest
from sympy import (
    Add,
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    N,
    Rational,
    S,
    exp,
    ode_order,
    simplify,
    symbols,
)

from delierium import ParametricSolution, PartialSolution, integrate_ode
from delierium.integration import _by_linear_operator, _by_lower_order
from delierium.lower_equations import _by_operators, _lowered, _reductions
from delierium.order_reductions import solution_back
from delierium.reduced_curves import _concrete
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

A = symbols("a")
BY_NUMBER = {e.number: e for e in equations()}
LOWERED = (Path(__file__).parent / "polyanin_zaitsev" / "lowered.txt").read_text().split()
LOWERED_AT_ORDER = (
    (Path(__file__).parent / "polyanin_zaitsev" / "lowered_at_order.txt").read_text().split()
)
QUICK = {"3.4.1.10", "3.5.1.8", "3.5.1.11", "3.5.1.13", "3.5.1.15", "4.2.6.1", "4.2.6.23"}
QUICK |= {"3.4.1.7", "3.4.1.84", "3.4.4.1", "3.5.1.17", "3.5.3.34", "4.2.4.8"}


def in_jet_variables(
    ode: Expr, found: PartialSolution
) -> tuple[Expr, Expr, dict[Dummy, Expr], list[Dummy]]:
    """The ODE in x, y, ..., y^(n), found.equation in the total derivatives of
    s and u, and these in x, y, ..., y^(n), arbitrary functions replaced by the
    same polynomials in all of them."""
    n = ode_order(ode, y)
    jet = [Dummy(f"y{k}", positive=True) for k in range(n + 1)]

    def in_jet(e: Expr) -> Expr:
        for k in range(n, 0, -1):
            e = e.subs(y.diff(x, k), jet[k])
        return e.subs(y, jet[0])

    def total(e: Expr) -> Expr:
        return e.diff(x) + sum(e.diff(jet[k]) * jet[k + 1] for k in range(n))

    new = found.substitution.lhs
    (s,) = new.args
    at_s = x if found.variable is None else in_jet(found.variable.rhs)
    # u and s as symbols U0, S0 with the total derivatives U1, S1, ...: the
    # quotients d^k u/ds^k stay small (5.2.6.7: seconds instead of minutes)
    U, V = ([Dummy(f"{name}{k}") for k in range(n + 1)] for name in "US")
    values: list[Expr] = [U[0]]
    for _ in range(n - 1):
        last = values[-1]
        change = sum(last.diff(z[k]) * z[k + 1] for z in (U, V) for k in range(n))
        values.append(change / V[1])
    meaning = {}
    for names, start in ((U, in_jet(found.substitution.rhs)), (V, at_s)):
        level = start
        for symbol in names[:n]:
            meaning[symbol] = level
            level = total(level)
    reduced = found.equation.lhs - found.equation.rhs
    for k in range(n - 1, 0, -1):
        reduced = reduced.subs(new.diff(s, k), values[k])
    reduced = reduced.subs(new, values[0])
    if s != x:
        reduced = reduced.subs(s, at_s)
    equation, reduced, *levels = _concrete([in_jet(ode).doit(), reduced.doit(), *meaning.values()])
    return equation, reduced, dict(zip(meaning, levels, strict=True)), jet


def vanishes_at(
    equation: Expr, reduced: Expr, meaning: dict[Dummy, Expr], top: Dummy, point: dict[Expr, Expr]
) -> bool | None:
    """reduced = 0 where equation = 0, at values of all variables but top =
    y^(n); None if a value is not real or not finite. For F(...) = 0, not
    linear in top: both are equal at some top."""
    equation = equation.subs(point)
    slope = equation.diff(top)
    if slope == 0:
        return None
    nonlinear = slope.has(top)
    value = Rational(7, 5) if nonlinear else N(-equation.subs(top, 0) / slope, 60)
    if value.has(S.NaN, S.ComplexInfinity) or value.free_symbols:
        return None
    at = {**point, top: value}
    # numbers for the total derivatives: together they are too large (5.2.6.68)
    at |= {symbol: N(level.subs(at), 60) for symbol, level in meaning.items()}
    terms = [N(t.subs(at), 30) for t in Add.make_args(reduced)]
    if nonlinear:
        terms.append(N(-equation.subs(top, value), 30))
    if any(t.has(S.NaN, S.ComplexInfinity) or t.free_symbols for t in terms):
        return None
    if any(abs(t.as_real_imag()[1]) > 1e-20 for t in terms):
        # u is taken as positive where roots are combined
        return None
    return bool(abs(sum(terms)) <= 1e-12 * sum(abs(t) for t in terms))


def remains_true(ode: Expr, found: PartialSolution) -> bool:
    """found.equation holds on the solutions of the ODE, at three random
    points."""
    equation, reduced, meaning, jet = in_jet_variables(ode, found)
    rng = random.Random(3)
    names = set().union(*(e.free_symbols for e in (equation, reduced, *meaning.values())))
    variables = sorted(names - {jet[-1], *meaning}, key=str)
    checked = []
    for _ in range(30):
        point = {v: Rational(rng.randint(31, 169), 100) for v in variables}
        # x y' - 3 y > 0 at some points
        point[jet[1]] = point.get(jet[1], S.One) * rng.choice((1, 6))
        checked.append(vanishes_at(equation, reduced, meaning, jet[-1], point))
        if checked[-1] is False or checked.count(True) == 3:
            break
    return checked.count(True) == 3


@pytest.mark.parametrize(
    "number", [n if n in QUICK else pytest.param(n, marks=pytest.mark.slow) for n in LOWERED]
)
def test_handbook(number):
    check_lowered(BY_NUMBER[number].parsed())


@pytest.mark.slow
@pytest.mark.parametrize("number", LOWERED_AT_ORDER)
def test_handbook_at_order(number):
    """At order 5 or 6."""
    check_lowered(BY_NUMBER[number].at_order())


def check_lowered(ode: Expr) -> None:
    (found,) = _lowered(ode, y, x)
    n = ode_order(ode, y)
    # u = y'' + a y: two orders less
    m = ode_order(found.substitution.rhs, y)
    assert ode_order(found.equation.lhs - found.equation.rhs, found.substitution.lhs) == n - m
    assert not found.equation.has(y)
    assert remains_true(ode, found)


def test_wrong_equation_is_rejected():
    ode = BY_NUMBER["4.2.6.1"].parsed()
    (found,) = _lowered(ode, y, x)
    wrong = Eq(found.equation.lhs + found.substitution.lhs / 50, 0)
    assert remains_true(ode, found)
    assert not remains_true(ode, replace(found, equation=wrong))


@pytest.mark.parametrize(
    "number",
    [
        # y does not occur, x does not occur, y'/y as the new function
        "3.2.4.3",
        "3.2.4.139",
        "3.4.1.57",
        # integrate does not end on the last quadrature
        "3.3.1.2",
    ],
)
def test_solved_by_lower_order(number):
    ode = BY_NUMBER[number].parsed()
    solutions = _by_lower_order(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == 3
        assert residual(ode, solution, 3)


@pytest.mark.parametrize(
    "g, rhs",
    [
        (x**2, lambda w: w.diff(x) * w.diff(x, 2) / w),
        (exp(x), lambda w: w**2 * w.diff(x)),
        (symbols("a") * x + 3, lambda w: w**2 * w.diff(x)),
    ],
)
def test_solved_by_shift(g, rhs):
    ode = (y + g).diff(x, 3) - rhs(y + g)
    solutions = _by_lower_order(ode, y, x)
    assert solutions
    for solution in solutions:
        assert solution.lhs == x
        assert len(constants(solution)) == 3
        assert residual(ode, solution, 3)


def test_shift_of_both_variables():
    """Two linear functions, both zero at (x0, y0)."""
    (found,) = _lowered(BY_NUMBER["3.5.1.12"].parsed(), y, x)
    a, b, c, al, be, ga = symbols("a b c al be ga")
    s = found.variable.rhs
    at = {a: 1, b: 1, c: 2, al: 1, be: -1, ga: 4}
    # the lines x + y + 2 = 0 and x - y + 4 = 0
    assert simplify(s.subs(at) - (y - 1) / (x + 3)) == 0


@pytest.mark.parametrize("q", [x**2 + 1, x * (x + 2), (x + 1) ** 2, 2 * x**2 + x + 1])
def test_solved_by_quadratic(q):
    """u = y/q, t = int dx/q: autonomous, x by a tangent, tanh or 1/t."""
    ode = q**2 * y.diff(x, 3) - exp(y / q) * q * (y / q).diff(x)
    solutions = _by_lower_order(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == 3
        assert residual(ode, solution, 3)


@pytest.mark.parametrize("w", [x * y, x**2 * y])
def test_solved_by_product(w):
    """w''' = e**w w' for w = x**m y."""
    ode = w.diff(x, 3) - exp(w) * w.diff(x)
    solutions = _by_lower_order(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == 3
        assert residual(ode, solution, 3)


def test_back_from_logarithm():
    """x and y = log(w) along v = x e**y = t, u = x y' = 2."""
    ode = Function("f")(x * exp(y)) - x**3 * y.diff(x, 3)
    found, back = _reductions(ode, y, x)
    reduction = next(r for r in found if r.logarithmic)
    t, C = symbols("t C", positive=True)
    at = next(v for v, value in back.items() if value == x)
    _, at_x, at_y = solution_back(reduction, (t, t, S(2)), at, C, lambda f, v: f.integrate(v))
    assert simplify(at_x * at_y.diff(t) / at_x.diff(t) - 2) == 0
    assert simplify(at_x * exp(at_y) - t) == 0


def test_weight_of_one_term():
    """F(...) = 0 has no second term to compare with."""
    F, k = Function("F"), symbols("k")
    ode = F(x**k * y, x ** (k + 1) * y.diff(x), x ** (k + 3) * y.diff(x, 3))
    (found,) = _lowered(ode, y, x)
    assert found.variable.rhs == x**k * y
    assert remains_true(ode, found)
    assert _lowered(F(x**k * y, x**k * y.diff(x), y.diff(x, 3)), y, x) == []


@pytest.mark.parametrize(
    "ode, order",
    [
        # G itself an argument
        (y.diff(x, 4) - A**2 * y - Function("f")(x, y.diff(x, 2) + A * y), 2),
        # two arguments with the common factor D - 1
        (Function("F")(x, y.diff(x, 2) - y, y.diff(x, 3) - y), 2),
    ],
)
def test_operator(ode, order):
    ((equation, u, G),) = _by_operators(ode, y, x)
    assert ode_order(equation.lhs, u) == order
    assert remains_true(ode, PartialSolution((), equation, Eq(u, G), None))


def test_no_operator():
    f = Function("f")
    # D**4 + 1 is no multiple of D**2 + 1
    assert _by_operators(y.diff(x, 4) + y - f(x, y.diff(x, 2) + y), y, x) == []
    # coefficients that depend on x
    assert _by_operators(y.diff(x, 3) - f(x, y.diff(x) - x * y), y, x) == []


@pytest.mark.parametrize(
    "u, lower",
    [
        (y.diff(x, 2) - y, lambda u: u.diff(x) - u**2),
        (y.diff(x, 2) + A * y, lambda u: u.diff(x) - x * u**2),
    ],
)
def test_solved_by_operator(u, lower):
    ode = lower(u).doit()
    solutions = _by_linear_operator(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == 3
        assert residual(ode, solution, 3)


def test_quadratic_that_does_not_fit():
    """x stays: f(y/q) with the wrong power of q in front."""
    f, q = Function("f"), x**2 + 1
    assert _lowered(q**2 * y.diff(x, 3) - f(y / q), y, x)
    assert _lowered(q**3 * y.diff(x, 3) - f(y / q), y, x) == []


def test_no_shift_with_derivatives():
    """(y y'' - y'**2)**n: y - y'**2/y'' is no new function, y' = u(y) is."""
    (found,) = _lowered(BY_NUMBER["4.2.1.29"].parsed(), y, x)
    assert found.variable.rhs == y
    assert found.substitution.rhs == y.diff(x)


def test_partial_solves_where_it_can():
    solutions = integrate_ode(BY_NUMBER["3.3.2.18"].parsed(), y, x, partial=True)
    assert all(isinstance(s, ParametricSolution) for s in solutions)
    (found,) = integrate_ode(BY_NUMBER["4.2.6.23"].parsed(), y, x, partial=True)
    assert isinstance(found, PartialSolution)


def test_names_of_the_ode_are_kept():
    s, u = symbols("s u")
    ode = y.diff(x, 3) - s * y**u
    (found,) = _lowered(ode, y, x)
    assert found.variable.lhs != s
    assert {s, u} <= found.equation.free_symbols


def test_no_reduction():
    F = Function("F")
    assert _lowered(y.diff(x, 3) - F(x, y), y, x) == []
    assert _by_lower_order(y.diff(x, 3) - F(x, y), y, x) == []
    # linear, or of order 2: other methods
    assert _lowered(y.diff(x, 3) - y, y, x) == []
    assert _lowered(y.diff(x, 2) - y**2, y, x) == []
