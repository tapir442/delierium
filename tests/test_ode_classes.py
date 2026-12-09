"""ODE classes solved by transformations (#218): Riccati equations by a
particular solution."""

import pytest
from sympy import Function, S, exp, integrate, symbols

from delierium import integrate_ode
from delierium.ode_classes import riccati_coefficients, riccati_particular, riccati_solution

from .polyanin_zaitsev import equations
from .test_integration import constants, residual

x, a, b, c, n, m, lam = symbols("x a b c n m lam")
y = Function("y")(x)
BY_NUMBER = {e.number: e for e in equations()}


@pytest.mark.parametrize(
    "P, Q, R, particular",
    [
        # Polyanin-Zaitsev 1.2.2.5
        (S.One, S.Zero, a * n * x ** (n - 1) - a**2 * x ** (2 * n), a * x**n),
        # 1.2.3.34: the vertex -Q/(2 P), two terms
        (
            a * exp(lam * x),
            -2 * a * exp(lam * x) * (b * x**n + c),
            a * exp(lam * x) * (b * x**n + c) ** 2 + b * n * x ** (n - 1),
            b * x**n + c,
        ),
        # Bernoulli: R = 0
        (x, S.One, S.Zero, S.Zero),
    ],
)
def test_riccati_particular(P, Q, R, particular):
    y0 = riccati_particular(P, Q, R, x)
    assert y0 is not None
    assert (y0.diff(x) - P * y0**2 - Q * y0 - R).simplify() == 0
    assert (y0 - particular).simplify() == 0


def test_no_particular_solution():
    # y' = y**2 + x: Airy functions, no elementary particular solution
    assert riccati_particular(S.One, S.Zero, x, x) is None
    assert riccati_solution(S.One, S.Zero, x, x, y, symbols("C1"), integrate) is None


def test_riccati_coefficients():
    w = symbols("w")
    assert riccati_coefficients(a * w**2 + x * w, w) == (a, x, 0)
    assert riccati_coefficients(x * w + 1, w) is None
    assert riccati_coefficients(exp(w), w) is None


@pytest.mark.parametrize(
    "number",
    ["1.2.2.5", "1.2.2.40", "1.2.3.34", pytest.param("1.2.6.13", marks=pytest.mark.slow)],
)
def test_integrate_ode_riccati(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)
