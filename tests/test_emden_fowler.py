"""Generalized Emden-Fowler equations y'' = A x**n y**m y'**l by discrete
transformations (#218), without their coefficient (#155)."""

import pytest
from sympy import Abs, Integral, Rational, S, cancel, simplify, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.emden_fowler import (
    SlopeCurve,
    _all_ends,
    _back,
    _backlund,
    _projective,
    _swap,
    emden_fowler_curves,
    emden_fowler_image,
    emden_fowler_parameters,
    emden_fowler_path,
)
from delierium.ode_classes import curve_is_real
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, a, m, n, t = symbols("A a m n t")
CONSTANTS = symbols("C1 C2")


def test_emden_fowler_parameters():
    w0, w1 = symbols("w0 w1")
    assert emden_fowler_parameters(a * x**n * w0**m * w1**3, x, w0, w1) == (a, n, m, 3)
    assert emden_fowler_parameters(w0 + w1, x, w0, w1) is None
    assert emden_fowler_parameters(w0**x, x, w0, w1) is None


def test_backlund_has_order_three():
    # B**3 = id on (n, m, l): the path back to an equation is never longer
    p = (a, Rational(-4, 3), Rational(-1, 2), S.Zero)
    q = emden_fowler_image(p, [("B", p)])
    r = emden_fowler_image(q, [("B", q)])
    assert emden_fowler_image(r, [("B", r)])[1:] == p[1:]


def test_emden_fowler_path():
    A = symbols("A")
    # 2.3.1.17 to y'' = a y**(-4) by the Bäcklund and the projective map
    path = emden_fowler_path((A, Rational(-4, 3), Rational(-1, 2), S.Zero))
    assert [step for step, _ in path] == ["B", "P"]
    # autonomous already, or no chain: None
    assert emden_fowler_path((A, S.Zero, m, S.Zero)) is None
    assert emden_fowler_path((A, S.One, S.One, S.Zero)) is None


@pytest.mark.parametrize("number", ["2.3.1.17", "2.5.2.14", "2.5.2.16"])
def test_integrate_ode_emden_fowler(number):
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == 2
        assert residual(ode, solution, 2)


IMAGES = [
    (S.Zero, S(-4), S.Zero),
    (S.Zero, S(-1), S(2)),
    (S(3), S.Zero, Rational(1, 2)),
    (S(-1), S.Zero, S.One),
    (S.One, S.One, S.Zero),
    (S(2), Rational(-5, 3), S.Zero),
    (S.One, Rational(-1, 2), S.Zero),
    (Rational(-15, 7), S(2), S.Zero),
]


def holds(curve, values, powers, t):
    """u is the slope of the curve, and y'' = curve.A x**n y**m u**l, at a point."""
    n, m, l = powers
    X, Y, U = curve.x, curve.y, curve.u
    while any(e.has(*values) for e in (X, Y, U)):
        X, Y, U = (e.xreplace(values) for e in (X, Y, U))
    point = {t: Rational(13, 10), CONSTANTS[0]: Rational(31, 10), CONSTANTS[1]: Rational(1, 5)}
    exact = [U * X.diff(t) - Y.diff(t), U.diff(t) - curve.A * X**n * Y**m * U**l * X.diff(t)]
    # the derivatives of the antiderivatives are taken: any value for these
    free = [e.xreplace({i: Rational(7, 5) for i in e.atoms(Integral)}).subs(point) for e in exact]
    return all(abs(complex(e.evalf(30))) < 1e-15 for e in free)


@pytest.mark.parametrize("powers", IMAGES)
def test_ends(powers):
    t = symbols("t", positive=True)
    ends = list(_all_ends((A, *powers), t, CONSTANTS))
    assert ends
    assert all(holds(curve, values, powers, t) for curve, values in ends)


@pytest.mark.parametrize(
    "name, step, before",
    [("S", _swap, (3, 0, 0)), ("P", _projective, (-6, 3, 0)), ("B", _backlund, (0, 2, 0))],
)
def test_back(name, step, before):
    """The curves one step back satisfy the equation before it, on one branch at least."""
    t = symbols("t", positive=True)
    p = (A, *map(S, before))
    ends = list(_all_ends(step(p), t, CONSTANTS))
    back = [(_back(curve, name, p), values) for curve, values in ends]
    assert any(holds(curve, values, before, t) for curve, values in back)
    # with another coefficient on none
    wrong = [(SlopeCurve(c.x, c.y, c.u, 2 * c.A), values) for c, values in back]
    assert not any(holds(curve, values, before, t) for curve, values in wrong)


def test_slope_of_the_swap():
    t = symbols("t", positive=True)
    (curve, values), *_ = _all_ends((A, S(3), S.Zero, S.Zero), t, CONSTANTS)
    back = _back(curve, "S", (S.One, S.Zero, S(3), S(3)))
    assert (back.x, back.y, back.A) == (curve.y, curve.x, -curve.A)
    assert cancel(back.u * curve.u) == 1 and values


@pytest.mark.parametrize(
    "number",
    ["2.3.1.9", "2.3.1.12", "2.3.1.14", "2.3.1.27", "2.5.2.12", "2.5.2.36", "2.5.2.53", "2.5.2.83"],
)
def test_fractional_powers(number):
    """One equation or two for each root; 2.3.1.14 gave Abs, of a square's root."""
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution) and not s.x.has(Abs) and not s.y.has(Abs)
        assert len(constants(s)) == 2
        assert residual(ode, s, 2)


def test_scaling_of_x():
    """m + l = 1: A by a scaling of x, y'' = A x y."""
    p = (A, S.One, S.One, S.Zero)
    curves = emden_fowler_curves(p, None, CONSTANTS)
    assert [simplify(X.diff(t) ** 3 * A) for t, X, _ in curves] == [-1, 1]


def test_tiny_terms_hide_no_wrong_curve():
    # y = 1e-20 t**3: every term of y'' = 6 y/x**2 is tiny, not only the sum
    ode = y.diff(x, 2) - 6 * y / x**2
    small = Rational(1, 10**20)
    assert curve_is_real(ode, (t, t, small * t**3), x, y, 2)
    assert curve_is_real(ode, (t, t, small * t**4), x, y, 2) is None
    assert residual(ode, ParametricSolution(t, t, small * t**3), 2)
    assert not residual(ode, ParametricSolution(t, t, small * t**4), 2)
