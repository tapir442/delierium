"""The first-order equation that remains of second-order ODEs with arbitrary
functions (#276): integrate_ode(..., partial=True), Polyanin-Zaitsev 2.9."""

from pathlib import Path

import pytest
from sympy import Add, Derivative, Eq, Function, Rational, Symbol, nsolve, ode_order, symbols
from sympy.core.function import AppliedUndef

from delierium import PartialSolution, integrate_ode
from tests.polyanin_zaitsev import equations, x, y

BY_NUMBER = {e.number: e for e in equations()}
NUMBERS = (Path(__file__).parent / "polyanin_zaitsev" / "partial.txt").read_text().split()
f, g, F = symbols("f g F", cls=Function)
first, second = y.diff(x), y.diff(x, 2)


def concrete(e):
    """The same cubic polynomial for all occurrences of an arbitrary function."""

    def value(h):
        k = sum(map(ord, h.func.__name__)) % 7
        return Rational(k + 5, 4) + Add(
            *(Rational(k + j + 2, 5) * u + u**3 / (k + j + 9) for j, u in enumerate(h.args))
        )

    known = {y.func, Function("u"), Function("u1")}
    return e.replace(lambda h: isinstance(h, AppliedUndef) and h.func not in known, value).doit()


def remainder(found):
    """What vanishes on the solutions, in x, y, y', y''."""
    if found.substitution is None:
        return (found.equation.lhs - found.equation.rhs).diff(x)
    u, value = found.substitution.args
    s, at = found.variable.args if found.variable is not None else (x, x)
    slope = symbols("slope")
    e = concrete(found.equation.lhs - found.equation.rhs).subs(Derivative(u, s), slope)
    return e.subs(u, value).subs(s, at).subs(slope, value.diff(x) / at.diff(x))


POINT = (Rational(6, 5), Rational(7, 5), Rational(23, 10))


def second_derivative(e, q):
    """A root q of e, from several starting points."""
    for start in (1, -5, 5, -50, 50, -500):
        try:
            root = nsolve(e, q, start + 1j, prec=40, maxsteps=200, verify=False)
        except (ValueError, ZeroDivisionError):
            continue
        if abs(e.subs(q, root).evalf(40)) < 1e-25:
            return root
    raise AssertionError("no root found")


def check(ode, found):
    """At a point (x, y, y') and the y'' of the ODE the remainder is 0, at
    another y'' it is not."""
    jet = symbols("X Y P Q")
    values = {
        s: Rational(2 * k + 5, 4) for k, s in enumerate(sorted(ode.free_symbols - {x}, key=str))
    }

    def at_point(e):
        e = concrete(e).subs(values)
        e = e.subs(second, jet[3]).subs(first, jet[2]).subs(y, jet[1]).subs(x, jet[0])
        return e.subs(dict(zip(jet, POINT, strict=False))).doit()

    left, right = at_point(ode), at_point(remainder(found))
    q = second_derivative(left, jet[3])
    assert abs(right.subs(jet[3], q).evalf(40)) < 1e-20
    assert abs(right.subs(jet[3], q + 1).evalf(40)) > 1e-6


# F(x, y, y') = C1; u(x); u(y); u(s); not solved for y''
FAST = {"2.9.2.28", "2.9.4.52", "2.9.6.8", "2.9.6.2", "2.9.6.4", "2.9.6.48", "2.9.6.58"}


@pytest.mark.parametrize(
    "number", [n if n in FAST else pytest.param(n, marks=pytest.mark.slow) for n in NUMBERS]
)
def test_handbook(number):
    ode = BY_NUMBER[number].parsed()
    (found,) = integrate_ode(ode, y, x, partial=True)
    assert isinstance(found, PartialSolution)
    assert found.solutions == ()
    unknown = y if found.substitution is None else found.substitution.lhs
    assert ode_order(found.equation.lhs - found.equation.rhs, unknown) == 1
    check(ode, found)


def test_wrong_equation():
    """The check rejects a wrong remaining equation."""
    ode = second - f(x) * g(first)
    (found,) = integrate_ode(ode, y, x, partial=True)
    wrong = PartialSolution((), Eq(found.equation.lhs, 2 * found.equation.rhs), found.substitution)
    check(ode, found)
    with pytest.raises(AssertionError):
        check(ode, wrong)


def test_general_solution_first():
    """A solved equation is returned as without partial=True."""
    ode = second - f(y) * first**2 - g(x) * first
    found, solved = integrate_ode(ode, y, x, partial=True), integrate_ode(ode, y, x)
    assert [str(s) for s in found] == [str(s) for s in solved]


def test_names():
    """u, s and C1 are renamed where the ODE has them."""
    s, u = Symbol("s"), Function("u")
    (found,) = integrate_ode(second - u(y / x) / (s * x), y, x, partial=True)
    assert found.variable == Eq(Symbol("s1"), y / x)
    assert found.substitution == Eq(Function("u1")(Symbol("s1")), first)
    C1 = Symbol("C1")
    (found,) = integrate_ode(second - f(y) * first - C1 * g(x), y, x, partial=True)
    assert found.equation.rhs == Symbol("C11")


def test_remaining_equation_solved():
    """y'' = f(x) g(y'): u' = f(x) g(u) is separable."""
    (found,) = integrate_ode(second - f(x) * g(first), y, x, partial=True)
    (solution,) = integrate_ode(found.equation, found.substitution.lhs, x)
    assert solution.has(Symbol("C1"))


@pytest.mark.parametrize("ode", [second - F(x, y), second + f(x) * y - y**3])
def test_nothing_remains(ode):
    """No coordinates found: the search by symmetries as without partial=True."""
    with pytest.raises(NotImplementedError):
        integrate_ode(ode, y, x, partial=True)
