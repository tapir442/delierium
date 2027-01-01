"""Equations y'' = y'**l (A x**n1 y**m1 + B x**n2 y**m2) by transformations (#276)."""

import pytest
from sympy import Rational, S, airybi, sqrt, symbols

from delierium import ParametricSolution, integrate_ode
from delierium.integration import _second_order_by_two_terms
from delierium.two_terms import _MAPS, SlopeCurve, Term, _back, two_term_path
from tests.polyanin_zaitsev import equations, x, y
from tests.test_integration import constants, residual

BY_NUMBER = {e.number: e for e in equations()}
A, B, C1, t = symbols("A B C1 t")


@pytest.mark.parametrize(
    "number",
    [
        "2.4.2.40",  # autonomous, by the inverse step
        "2.4.2.78",  # Airy's equation with a constant
        "2.6.2.20",  # autonomous, with a symbol l
        "2.6.2.24",  # a logarithm
    ],
)
def test_integrate_ode(number):
    ode = BY_NUMBER[number].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution)
        assert len(constants(s)) == 2
        assert residual(ode, s, 2)


@pytest.mark.parametrize("number", ["2.4.2.40", "2.4.2.78", "2.6.2.24"])
def test_the_residual_finds_another_equation(number):
    ode = BY_NUMBER[number].parsed()
    solutions = _second_order_by_two_terms(ode, y, x)
    assert solutions
    for s in solutions:
        assert not residual(ode + y.diff(x, 2) / 100, s, 2)


def test_integral_not_evaluated():
    """y = C1 + int ...: solve evaluated the integral and did not end."""
    ode = BY_NUMBER["2.6.2.57"].parsed()
    solutions = integrate_ode(ode, y, x)
    assert solutions
    assert all(len(constants(s)) == 2 and residual(ode, s, 2) for s in solutions)


def test_constants_get_other_names():
    ode = y.diff(x, 2) - y.diff(x) ** 2 * (C1 * y + x)
    solutions = _second_order_by_two_terms(ode, y, x)
    assert solutions
    for s in solutions:
        assert symbols("C2") in s.x.free_symbols
        X, Y = (e.subs(C1, 3) for e in (s.x, s.y))
        assert residual(ode.subs(C1, 3), ParametricSolution(s.parameter, X, Y), 2)


@pytest.mark.parametrize("name", ["swap", "projective", "by slope", "to slope"])
def test_each_step_back(name):
    """A curve with x, y, y' free at a point: y'' = dp/dx of the curve mapped back is
    the right side before the step, if that of the image holds on the curve."""
    before = {
        "by slope": (Term(A, S(2), S.One, S(3)), Term(B, S(4), S.Zero, S(3))),
        "to slope": (Term(A, S(2), S(3), S.Zero), Term(B, S(4), S.Zero, S.Zero)),
        "projective": (Term(A, S(2), S(3), S.Zero), Term(B, S(4), S(5), S.Zero)),
        "swap": (Term(A, S(2), S(3), S.One), Term(B, S(4), S(5), S(2))),
    }[name]
    X, Y, P = symbols("X Y P", positive=True)

    def right(terms, curve):
        return sum(c * curve.x**n * curve.y**m * curve.p**l for c, n, m, l in terms)

    after = _MAPS[name](before)
    curve = SlopeCurve(X, Y, P)
    back = _back(curve, name, before)
    second = right(after, curve)
    along = [e.diff(X) + P * e.diff(Y) + second * e.diff(P) for e in back]
    values = {X: Rational(6, 5), Y: Rational(7, 5), P: Rational(8, 5), A: 2, B: 3}
    assert abs((along[1] / along[0] - back.p).subs(values).evalf(30)) < 1e-20
    assert abs((along[2] / along[0] - right(before, back)).subs(values).evalf(30)) < 1e-20


@pytest.mark.parametrize(
    "rhs",
    [
        A * y**2 + B * x,  # the first Painlevé equation
        A * y**2 + B * y,  # autonomous: solved by its symmetries
        A * x * y**2,
        A * y / x**5 + B / x**3,  # linear: y'' = A x y + B by x = 1/t, y = w/t
        A / x**3 + B * y**2 / x**5,  # autonomous by x = 1/t, y = w/t
        A * x * y**2 + B * x + y,
        y.diff(x) ** 2 * (A * y + B * x) + sqrt(y + x),
    ],
)
def test_other_equations(rhs):
    assert _second_order_by_two_terms(y.diff(x, 2) - rhs, y, x) == []


def test_no_chain_to_painleve():
    terms = Term(A, S.Zero, S(2), S.Zero), Term(B, S.One, S.Zero, S.Zero)
    assert two_term_path(terms) is None


def test_airy_derivative_in_a_curve():
    """mpmath has no function airybiprime."""
    w = airybi(t)
    curve = ParametricSolution(t, t, w)
    assert residual(y.diff(x, 2) - x * y, curve, 2)
    assert not residual(y.diff(x, 2) - 2 * x * y, curve, 2)
