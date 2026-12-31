"""The table of solvable Abel equations y y' - y = f(x) (abel_table, #218):
every entry's curve satisfies its equation, for parameters chosen at random
and A (or B) from the relation; and integrate_ode finds the curves for
equations of the handbook."""

import pytest
from sympy import Function, Rational, solve

from delierium import integrate_ode
from delierium.abel_table import TABLE, A, B, a, m, n, s, tau, x
from delierium.ode_classes import curve_satisfies

from .polyanin_zaitsev import equations
from .polyanin_zaitsev import x as px
from .polyanin_zaitsev import y as py
from .test_integration import constants, residual

y = Function("y")(x)
VALUES = {
    a: Rational(7, 5),
    m: Rational(5, 7),
    n: Rational(2, 5),
    B: Rational(3, 7),
    A: Rational(4, 9),
}


def _holds(entry, sign, other=()):
    values = {**VALUES, **dict(other)}
    target = entry.parameters[0]
    if entry.relation is not None and target != a:
        values.pop(target)
        roots = solve(entry.relation.subs({s: sign, **values}), target)
        if not roots:
            return False
        values[target] = roots[0]
    f = entry.f.subs({s: sign, **values})
    curve = (tau, entry.X.subs({s: sign, **values}), entry.Y.subs({s: sign, **values}))
    return curve_satisfies(y * y.diff(x) - y - f, curve, x, y, 1)


@pytest.mark.parametrize("index", range(len(TABLE)), ids=lambda i: str(TABLE[i].number))
def test_table_entry(index):
    entry = TABLE[index]
    assert _holds(entry, 1) or _holds(entry, -1)


def test_both_forms_of_entry_10():
    # as in the handbook: not for m = 9/5, so not for a symbol m either
    first, second = (e for e in TABLE if e.number == 10)
    values = [((m, Rational(5, 7)),), ((m, Rational(9, 5)),)]
    assert [_holds(first, 1, v) for v in values] == [True, False]
    assert [_holds(second, 1, v) for v in values] == [True, True]


BY_NUMBER = {e.number: e for e in equations()}


@pytest.mark.parametrize("number", ["1.3.1.5", "1.3.1.16", "1.3.1.26", "1.3.1.53", "1.3.2.2"])
def test_integrate_ode_by_table(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, py, px)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)
