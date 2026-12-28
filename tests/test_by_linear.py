"""Nonlinear ODEs solved by linear ones: the Schwarzian type 2 y' y''' - 3 y''**2 =
f(x) y'**2 + g(y) y'**4 and the like (#276, Polyanin-Zaitsev 3.4, 3.5.4)."""

import random
from dataclasses import replace
from itertools import pairwise
from pathlib import Path

import mpmath
import pytest
from sympy import (
    Add,
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Pow,
    Rational,
    S,
    Symbol,
    exp,
    lambdify,
    ode_order,
    solve,
    sqrt,
    symbols,
)
from sympy.core.function import AppliedUndef

from delierium import PartialSolution, integrate_ode
from delierium.by_linear import schwarzian_form
from delierium.first_integrals import _values
from delierium.integration import _by_schwarzian
from tests.polyanin_zaitsev import equations, x, y

BY_NUMBER = {e.number: e for e in equations()}
LEFT_OVER = (Path(__file__).parent / "polyanin_zaitsev" / "by_linear.txt").read_text().split()
LEFT = 2 * y.diff(x) * y.diff(x, 3) - 3 * y.diff(x, 2) ** 2


def germ(e: Expr, v: Symbol, at, known: dict):
    """t -> e(v = at + t), up to t**3 exact in the derivatives: an integral
    Integral(h, (r, v)) is a number (the same for the same integral) plus the
    Taylor polynomial of int h."""
    polynomials = {}
    for integral in sorted(e.atoms(Integral), key=lambda i: -i.count_ops()):
        if not e.has(integral):
            continue
        # Integral(h, (r, v)) or, without a new name, Integral(h, v)
        assert len(integral.limits) == 1
        assert integral.limits[0][-1] == v
        name = polynomials.setdefault(integral, Dummy("J"))
        e = e.xreplace({integral: name})
    coefficients = {}
    for integral, name in polynomials.items():
        key = integral.function.xreplace({integral.limits[0][0]: v})
        inner = germ(key, v, at, known)
        start = known.setdefault(key, mpmath.mpf(3 + len(known)) / 7)
        slopes = mpmath.taylor(inner, 0, 2)
        coefficients[name] = [start, *(s / (k + 1) for k, s in enumerate(slopes))]
    values = lambdify([v, *coefficients], e, "mpmath")

    def function(t):
        inside = [sum(c * t**k for k, c in enumerate(cs)) for cs in coefficients.values()]
        return values(at + t, *inside)

    return function


def slopes_of(relation: Eq, point: dict) -> tuple:
    """x, y, y', y'', y''' on A(y) = B(x) (relation y = B(x), x = B(y) or one with
    C1 linear in B); complex where the Bessel functions are."""
    known: dict = {}
    s = Symbol("s", positive=True)
    a, b = (e.subs(y, s) for e in relation.args)
    if a == x:  # x = B(y)
        a, b = b, a
    at_x, at_y = point[x], point[s]
    C1 = Symbol("C1")
    rest = {k: v for k, v in point.items() if k not in (x, s)}
    if b == x:
        at_x = germ(a.subs(rest), s, at_y, known)(0)
    elif a == s:
        at_y = germ(b.subs(rest), x, at_x, known)(0)
    else:
        goal = germ(a.subs(rest), s, at_y, known)(0)
        low, high = (germ(b.subs({**rest, C1: c}), x, at_x, known)(0) for c in (0, 1))
        rest[C1] = (goal - low) / (high - low)
    A = mpmath.taylor(germ(a.subs(rest), s, at_y, known), 0, 3)
    B = mpmath.taylor(germ(b.subs(rest), x, at_x, known), 0, 3)
    a1, a2, a3 = A[1], 2 * A[2], 6 * A[3]
    b1, b2, b3 = B[1], 2 * B[2], 6 * B[3]
    p = b1 / a1
    q = (b2 - a2 * p**2) / a1
    r = (b3 - a3 * p**3 - 3 * a2 * p * q) / a1
    return at_x, at_y, p, q, r


def holds(ode: Expr, relation: Eq, points: int = 3) -> bool:
    """The ODE on the solution at random points. y'**(5/2) is u**(-5) with u =
    y'**(-1/2), for one of both roots: the ODE must hold for one of them at
    each point, at points of them for the principal one."""
    jet = symbols("p q r", positive=True)
    sign = Dummy("sign")
    e = ode
    for k in (3, 2, 1):
        e = e.subs(y.diff(x, k), jet[k - 1])
    s = Symbol("s", positive=True)
    e = e.subs(y, s)
    odd = {w: sign * w for w in e.atoms(Pow) if w.base == jet[0] and w.exp.q == 2}
    e = e.xreplace(odd)
    parameters = sorted((e.free_symbols | relation.free_symbols) - {x, s, sign, *jet}, key=str)
    rng = random.Random(1)
    found = 0
    with mpmath.workdps(40):
        for _ in range(12 * points):
            point = {v: Rational(rng.randint(31, 169), 100) for v in (x, s, *parameters)}
            try:
                values = slopes_of(relation, point)
            except (ZeroDivisionError, mpmath.libmp.NoConvergence):
                continue
            fixed = {v: point[v] for v in parameters}
            f = lambdify([x, s, *jet, sign], e.subs(fixed), "mpmath")
            size = 1 + 2 * abs(values[2] * values[4]) + 3 * abs(values[3]) ** 2
            right, other = (abs(f(*values, c)) < 1e-9 * size for c in (1, -1))
            if not (right or other):
                return False
            found += right
            if found == points:
                return True
    return False


def jets_of(ode: Expr) -> tuple[Expr, list[Symbol]]:
    """The ODE in positive symbols y, y', y'', y''' and these."""
    jet = list(symbols("y p q r", positive=True))
    for k in (3, 2, 1):
        ode = ode.subs(y.diff(x, k), jet[k])
    return ode.subs(y, jet[0]), jet


def schwarzian(ode: Expr) -> bool:
    """The ODE is one of the three forms of the Schwarzian type."""
    e, jet = jets_of(ode)
    return ode_order(ode, y) == 3 and schwarzian_form(e, jet, x) is not None


def vanishes(e: Expr, solved: dict[Symbol, Expr]) -> bool:
    """e = 0 at three random points, solved giving some symbols by the others."""
    rng = random.Random(2)
    e, *values = _values([e, *solved.values()])
    solved = dict(zip(solved, values, strict=True))
    names = sorted(set().union(e.free_symbols, *(v.free_symbols for v in values)), key=str)
    for _ in range(3):
        point = {v: Rational(rng.randint(31, 169), 100) for v in names if v not in solved}
        for name, value in solved.items():
            point[name] = value.subs(point)
        terms = [abs(t.subs(point).evalf(40)) for t in Add.make_args(e.expand())]
        if abs(e.subs(point).evalf(40)) > 1e-25 * (1 + sum(terms)):
            return False
    return True


def one_equation_right(ode: Expr, found: PartialSolution) -> bool:
    """found.equation with v = y/sqrt(y') (or x sqrt(y')) follows from the ODE."""
    e, jet = jets_of(ode)
    v = found.substitution.lhs
    (t,) = v.args

    def total(f: Expr) -> Expr:
        return f.diff(x) + sum(f.diff(a) * b for a, b in pairwise(jet))

    at_v, _ = jets_of(found.substitution.rhs)
    rate = S.One if t == x else jet[1]
    second = total(total(at_v) / rate) / rate
    left = found.equation.lhs - found.equation.rhs
    left = left.subs(v.diff(t, 2), second).subs(v, at_v).subs(t, x if t == x else jet[0])
    return vanishes(left, {jet[3]: solve(e, jet[3])[0]})


def two_equations_right(ode: Expr, found: PartialSolution) -> bool:
    """The ODE follows from found.substitution, A(y) = B(x), where u1, u2 solve
    found.equation and w1, w2 found.second."""
    e, jet = jets_of(ode)
    s = found.variable.lhs

    def derivatives(side: Expr, equation: Eq, t: Symbol, at: Expr) -> list[Expr]:
        (second,) = equation.lhs.atoms(Derivative)
        unknown = second.expr
        rate = solve(equation, second)[0].coeff(unknown)
        functions = sorted((f for f in side.atoms(AppliedUndef) if f.args == (at,)), key=str)
        u = [Dummy(f"u{k}", positive=True) for k in range(4)]
        side = side.subs(dict(zip(functions, u[:2], strict=True)))

        def total(f: Expr) -> Expr:
            slopes = f.diff(u[0]) * u[2] + f.diff(u[1]) * u[3]
            return f.diff(t) + slopes + rate * (f.diff(u[2]) * u[0] + f.diff(u[3]) * u[1])

        result = [side]
        for _ in range(3):
            result.append(total(result[-1]))
        return [d.subs(t, jet[0] if t == s else x) for d in result[1:]]

    a1, a2, a3 = derivatives(found.substitution.lhs, found.second, s, y)
    b1, b2, b3 = derivatives(found.substitution.rhs, found.equation, x, x)
    _, p, q, r = jet
    solved = {p: b1 / a1, q: (b2 - a2 * p**2) / a1, r: (b3 - a3 * p**3 - 3 * a2 * p * q) / a1}
    return vanishes(e, solved)


@pytest.mark.parametrize("number", LEFT_OVER)
def test_linear_equations_that_remain(number):
    ode = BY_NUMBER[number].parsed()
    (found,) = _by_schwarzian(ode, y, x, partial=True)
    right = two_equations_right if found.second is not None else one_equation_right
    assert right(ode, found)
    wrong = replace(found, equation=Eq(found.equation.lhs, found.equation.rhs + S(1) / 9))
    if found.second is not None:
        u = found.equation.lhs.atoms(Derivative).pop().expr
        wrong = replace(found, equation=Eq(found.equation.lhs + u / 9, 0))
    assert not right(ode, wrong)


@pytest.mark.parametrize("number", ["3.4.1.73", "3.4.1.74", "3.4.1.75"])
def test_solved(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert holds(ode, solution)
    # another function on the right side
    factor = 1 + (y if solution.lhs == x else x) / 50
    assert not holds(ode, Eq(solution.lhs, solution.rhs * factor))


def test_partial():
    f = Function("f")
    ode = LEFT - f(x) * y.diff(x) ** 2 - y.diff(x) ** Rational(5, 2) / y
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert isinstance(found, PartialSolution)
    assert found.substitution.rhs == y / sqrt(y.diff(x))
    # solved where it can be
    (found,) = integrate_ode(ode.subs(f(x), 1 / x**2).doit(), y, x, partial=True)
    assert isinstance(found, Eq)


def test_other_equations():
    p, q, r, w = symbols("p q r w", positive=True)
    left = 2 * p * r - 3 * q**2
    jet = (w, p, q, r)
    for other in (w * p**2, exp(p), x * p**4, p ** Rational(5, 2), q * p):
        assert schwarzian_form(left - other, jet, x) is None
    assert schwarzian_form(2 * p * r - q**2 - x * p**2 - p**4, jet, x) is None
    assert _by_schwarzian(y.diff(x, 2) - y, y, x) == []
