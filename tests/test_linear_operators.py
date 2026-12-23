"""Ordinary linear differential operators (#23)."""

import pytest
from sympy import Function, Symbol, cancel, exp, simplify, sin, sqrt, symbols
from sympy.solvers.ode.riccati import solve_riccati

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


def _first(w):
    return _op(-w, 1)


def _logarithmic(L):
    return {cancel(-f.coefficients[0]) for f in L.right_factors()}


@pytest.mark.parametrize(
    ("L", "expected"),
    [
        (_op(-x, 0, 1), set()),  # Airy
        (_op(x**2 - 1, x, x**2), set()),  # Bessel, order 1
        (_op(-1 - x**2, 0, 1), {x}),
        (_op(0, 0, 0, 1), {0, 1 / x, 2 / x}),
        (_op(-a * (a - 1), 0, x**2), {a / x, (1 - a) / x}),
        (_op(-2, 0, 1), {sqrt(2), -sqrt(2)}),
        (_op(1, 1, 0, 1), set()),  # constants of degree 3: documented limit
        (_op(5), set()),
    ],
)
def test_right_factors(L, expected):
    found = _logarithmic(L)
    assert len(found) == len(expected)
    assert all(any(simplify(w - e) == 0 for e in expected) for w in found)


@pytest.mark.parametrize(
    "ws",
    [
        (1 / x, 1, x),
        (1 / x**2, a / x + b / (x - 1)),  # apparent singularities with parameters
        (1 / (2 * (x - sqrt(2))), 0),  # different exponents at conjugate poles
        (a / (x**2 - 2), x),
        (3 * x**2 / (x**3 - 2), 1),
        ((3 * x**2 + 1) / (2 * (x**3 + x + 1)), 1),
        (sqrt(2) / x, sqrt(2) / x + 1),
    ],
)
def test_right_factors_of_lclm(ws):
    L = _first(ws[0])
    for w in ws[1:]:
        L = L.lclm(_first(w))
    found = _logarithmic(L)
    assert len(found) == len(ws)
    assert all(any(simplify(w - f) == 0 for f in found) for w in ws)


@pytest.mark.parametrize("w", [x + 1 / (x - 1), 2 / x**2 + x**2, a / x, 1 / x**3 - 1 / x])
def test_right_factors_of_products(w):
    L = _first(1 / x**2) * _first(w)
    found = L.right_factors()
    assert any(simplify(f.coefficients[0] + w) == 0 for f in found)
    assert all(L.divmod_right(f)[1].is_zero() for f in found)


@pytest.mark.parametrize(("p", "q"), [(2 + 1 / x, -4 / x**2), (0, -2 / x**2)])
def test_right_factors_against_solve_riccati(p, q):
    # w' = -q - p w - w**2; SymPy finds only some of the solutions (none for (-2 x, 6))
    w = Function("w")(x)
    expected = [e.rhs for e in solve_riccati(w, x, cancel(-q), cancel(-p), cancel(-1))]
    L = _op(q, p, 1)
    found = _logarithmic(L)
    assert expected
    for r in expected:
        assert L.divmod_right(_first(r))[1].is_zero()
    assert found


def test_right_factors_errors():
    with pytest.raises(ValueError, match="zero operator"):
        _op(0).right_factors()
    with pytest.raises(NotImplementedError, match="combinations"):
        _op(-1, 0, 1).right_factors(limit=1)


AIRY = _op(-x, 0, 1)


def _product(L):
    P = _op(1)
    for factors in L.loewy():
        component = factors[0]
        for f in factors[1:]:
            component = component.lclm(f)
        P = P * component
    return P


@pytest.mark.parametrize("L", OPERATORS)
@pytest.mark.parametrize("M", OPERATORS)
def test_adjoint(L, M):
    assert L.adjoint().adjoint() == L
    assert (L * M).adjoint() == M.adjoint() * L.adjoint()


@pytest.mark.parametrize(
    ("L", "orders"),
    [
        (_first(a), [[1]]),
        (AIRY, [[2]]),
        (_first(1) * _first(1), [[1, 1]]),  # exp(x), x exp(x): equivalent factors
        (_op(-1, 2 - x, 1), [[1], [1]]),
        (_op(-2, -4 * x, 0, 1), [[3]]),  # symmetric square of Airy
        (_first(-1) * AIRY, [[1], [2]]),
        (AIRY * _first(1 / x), [[2], [1]]),
        (AIRY.lclm(_first(1)), [[1, 2]]),
        (_first(x) * _first(1 / x) * _first(1), [[1], [1, 1]]),
        (_first(1 / x).lclm(_first(x)) * _first(x**2), [[1, 1], [1]]),
        (_first(a / x) * _first(b) * _first(x), [[1], [1], [1]]),
        (_op(0, 0, 0, 1), [[1, 1, 1]]),
    ],
)
def test_loewy(L, orders):
    assert [[f.order for f in factors] for factors in L.loewy()] == orders
    assert all(simplify(c) == 0 for c in (_product(L) - L.monic()).coefficients)


def test_loewy_order():
    with pytest.raises(NotImplementedError, match="order 4"):
        _op(0, 0, 0, 0, 1).loewy()
    with pytest.raises(NotImplementedError, match="order 0"):
        _op(1).loewy()
