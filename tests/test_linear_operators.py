"""Ordinary linear differential operators (#23)."""

import pytest
from sympy import Function, Symbol, cancel, exp, simplify, sin, symbols

from delierium import LinearOperator

x = Symbol("x")
a, b = symbols("a b")
y = Function("y")(x)
D = LinearOperator((0, 1), x)


def _op(*coefficients):
    return LinearOperator(coefficients, x)


OPERATORS = [
    _op(1, x, x**2),
    _op(-1 / x, 1),
    _op(a, 1 / (x + 1), 0, x),
    _op(2, -3, 1),
]


@pytest.mark.parametrize("L", OPERATORS)
@pytest.mark.parametrize("M", OPERATORS)
def test_composition_is_application(L, M):
    f = sin(x) * x**3
    assert simplify((L * M)(f) - L(M(f))) == 0


@pytest.mark.parametrize("L", OPERATORS)
@pytest.mark.parametrize("M", OPERATORS)
def test_right_division(L, M):
    q, r = (L * M + _op(x, 1)).divmod_right(M)
    assert r.order < M.order or r.is_zero()
    assert q * M + r == L * M + _op(x, 1)


def test_ode_round_trip():
    # Kamke 2.201 (Schwarz, Example 2.1)
    ode = y.diff(x, 2) + (2 + 1 / x) * y.diff(x) - 4 / x**2 * y
    L = LinearOperator.from_ode(ode, y)
    assert L.order == 2
    assert cancel(L.ode(y) - ode) == 0
    assert L(1 / x**2 - 4 / (3 * x) + 2 / 3) == 0


def test_not_linear():
    with pytest.raises(ValueError, match="linear"):
        LinearOperator.from_ode(y.diff(x) - y**2, y)
    with pytest.raises(ValueError, match="linear"):
        LinearOperator.from_ode(y.diff(x) - 1, y)


def test_lclm_and_gcrd_rational():
    first, second = _op(-1 / x, 1), _op(-1, 1)  # solutions x and exp(x)
    L = first.lclm(second)
    assert L.order == 2
    assert L(x) == 0
    assert simplify(L(exp(x))) == 0
    assert L.gcrd(first) == first
    assert L.gcrd(second) == second
    assert first.gcrd(second) == _op(1)


def test_lclm_parameters():
    L = _op(-a, 1).lclm(_op(-b, 1))
    assert _op(a * b, -a - b, 1) == L


def test_gcrd_of_products():
    common = _op(-1 / x, 1)
    L, M = _op(1, 1) * common, _op(x, 0, 1) * common
    assert L.gcrd(M) == common


def test_zero_division():
    with pytest.raises(ZeroDivisionError):
        D.divmod_right(_op(0))


@pytest.mark.parametrize(
    ("L", "expected"),
    [
        (_op(-4 / x**2, 2 + 1 / x, 1), 1),  # Kamke 2.201
        (_op(0, 0, 1), 2),  # 1, x
        (_op(2 / x**2, 0, 1), 0),  # x**m: m**2 - m + 2 = 0 has no integer root
        (_op(-2 / x**2, 0, 1), 2),  # x**2, 1/x
        (_op(-1, 1), 0),  # exp(x)
        (_op(1, x), 1),  # 1/x
        (_op(0, 0, 0, 1), 3),
        (_op(-a, 1), 0),
    ],
)
def test_rational_solutions(L, expected):
    solutions = L.rational_solutions()
    assert len(solutions) == expected
    for s in solutions:
        assert L(s) == 0


def test_rational_solutions_from_lclm():
    L = _op(1, x).lclm(_op(-2 / x, 1))  # 1/x and x**2
    solutions = L.rational_solutions()
    assert len(solutions) == 2
    assert L(1 / x) == 0
    assert L(x**2) == 0
