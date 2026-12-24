"""Integrals of hyperexponential functions: F' = f for random F = G f."""

import random

import pytest
from sympy import Rational, atan, cancel, exp, log, simplify, sin, sqrt, symbols

from delierium.hyperexponential import (
    hyperexponential_integral,
    logarithmic_derivative,
    rational_integral,
)
from delierium.integration import _quadrature

x, a, b, c, k = symbols("x a b c k")


def _is_antiderivative(F, f):
    """F' = f, by F'/f = (F'/F) (F/f), both rational."""
    return cancel(logarithmic_derivative(F, x) * simplify(F / f)) == 1


@pytest.mark.parametrize("seed", range(12))
def test_recovers_rational_factor(seed):
    rng = random.Random(seed)
    base = rng.choice(
        [x**a * exp(b * x), exp(x**2 + a * x), (x**2 + a) ** b, (x - a) ** k * exp(1 / x)]
    )
    numerator = sum(rng.randint(-3, 3) * x**i for i in range(3)) + x**3
    G = numerator / rng.choice([1, x, (x + 1) ** 2, x**2 + 3, x**2 + a])
    r = logarithmic_derivative(base, x)
    f = cancel(G.diff(x) + G * r) * base
    F = hyperexponential_integral(f, logarithmic_derivative(f, x), x)
    assert F is not None
    assert _is_antiderivative(F, f)


@pytest.mark.parametrize("f", [exp(x**2), exp(x) / x, x**a * exp(-x), (x**2 + 1) ** a])
def test_no_elementary_integral(f):
    assert hyperexponential_integral(f, logarithmic_derivative(f, x), x) is None


def test_logarithmic_derivative_not_rational():
    assert logarithmic_derivative(sin(x), x) is None
    assert logarithmic_derivative(exp(exp(x)), x) is None


@pytest.mark.parametrize(
    "f",
    [
        (k * x + 1) / (a * x**2 + b * x + c),
        x**3 / (a * x**2 + b * x + c),
        1 / (x**2 * (a * x**2 + b * x + c)),
        1 / ((x - k) * (x**2 + b * x + c)),
        (x + sqrt(k**2 + c)) / ((x - a) * (x - b)),
    ],
)
def test_rational_integral(f):
    F = rational_integral(f, x)
    assert F.has(log)
    assert simplify(F.diff(x) - f) == 0


def test_rational_integral_limits():
    q = a * x**2 + b * x + c
    assert rational_integral(1 / q**2, x) is None
    assert rational_integral(1 / (x**3 + a * x + b), x) is None
    assert rational_integral(1 / (x**2 + 2 * x + 5), x) == atan(x / 2 + Rational(1, 2)) / 2


def test_quadrature_symbolic_quadratic():
    F = _quadrature(1 / (a * x**2 + b * x + c), x, x)
    s = sqrt(4 * a * c - b**2)
    assert simplify(F - 2 * atan((2 * a * x + b) / s) / s) == 0
