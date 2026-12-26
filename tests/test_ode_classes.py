"""ODE classes solved by transformations (#218): Riccati equations by a
particular solution, Abel equations with a constant or linear invariant,
generalized Emden-Fowler equations by discrete transformations, linear
second-order equations by a particular solution of their Riccati equation
or in Bessel and Whittaker functions."""

import pytest
from sympy import (
    Function,
    Integral,
    Pow,
    Rational,
    S,
    cos,
    exp,
    integrate,
    ode_order,
    simplify,
    sin,
    sinh,
    symbols,
    tanh,
)

from delierium import integrate_ode
from delierium.integration import _by_first_integral
from delierium.kernel_factors import (
    _divided,
    kernel_factor,
    kernel_left_factor,
    kernel_particular,
)
from delierium.ode_classes import (
    _exponential_form,
    _in_mathieu,
    abel_exchanged_curve,
    abel_first_coefficients,
    abel_first_particular,
    abel_first_solution,
    abel_first_to_second,
    abel_second_coefficients,
    abel_second_solution,
    changed_variable_solution,
    changed_variables,
    curve_satisfies,
    emden_fowler_image,
    emden_fowler_parameters,
    emden_fowler_path,
    exact_solution,
    exponential_solution,
    function_variable_solutions,
    gauss_solutions,
    hypergeometric_solutions,
    integrating_factor,
    invariant_lines,
    linear_coefficients,
    linear_second_solution,
    linear_solution,
    normal_form_solutions,
    riccati_coefficients,
    riccati_particular,
    riccati_solution,
    symmetric_power,
)

from .polyanin_zaitsev import equations
from .test_integration import constants, residual

x, a, b, c, n, m, lam = symbols("x a b c n m lam")
y = Function("y")(x)
F = Function("f")(x)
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
        # y'/y of 2.1.2.17: -Q/P - z, z = b x**n
        (
            -S.One,
            -a,
            b * (b * x ** (2 * n) + a * x**n - n * x ** (n - 1)),
            -a - b * x**n,
        ),
        # 2.1.3.42 (a = b = 0): without roots of (n + exp(x))**2, integrate hangs on them
        (-S.One, -c / (n + exp(x)), exp(x) / (n + exp(x)), (exp(x) - c) / (n + exp(x))),
    ],
)
def test_riccati_particular(P, Q, R, particular):
    y0 = riccati_particular(P, Q, R, x)
    assert y0 is not None
    assert not any(p.exp in (S.Half, -S.Half) for p in y0.atoms(Pow))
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


def test_abel_coefficients():
    w = symbols("w")
    assert abel_first_coefficients(w**3 + x, w) == (1, 0, 0, x)
    assert abel_first_coefficients(w**2, w) is None
    assert abel_second_coefficients((a * w**2 + 1) / (w + x), w) == (x, a, 0, 1)
    assert abel_second_coefficients(w**3 / (w + x), w) is None
    assert abel_second_coefficients(1 / (w**2 + 1), w) is None


def test_abel_no_solution():
    # y' = y**3 + x and y y' - y = x**2: invariants neither constant nor linear
    C1 = symbols("C1")
    assert abel_first_solution((S.One, S.Zero, S.Zero, x), x, y, C1, integrate) is None
    assert abel_second_solution((S.Zero, S.Zero, S.One, x**2), x, y, C1, integrate) is None


@pytest.mark.parametrize(
    "number",
    [
        # second kind: linear invariant, constant invariant, F1 = 0
        "1.3.3.69",
        "1.4.3.13",
        "1.3.4.4",
        # first kind: zero invariant, arbitrary functions
        "1.4.1.6",
        "1.4.1.10",
        "1.4.1.45",
        # second kind, table entry after a shift of xi (A xi**(-1/2))
        "1.3.2.1",
        # first kind by a particular solution: r = 0, a x, a x**2, a exp(lam x)
        "1.4.1.3",
        "1.4.1.2",
        "1.4.1.17",
        "1.4.1.22",
        # exchanged variables, Riccati in exp(k x): cosh, sin; first kind with r = a sinh
        "1.3.2.9",
        "1.3.2.12",
        "1.4.1.39",
    ],
)
def test_integrate_ode_abel(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)


def test_abel_first_particular():
    assert abel_first_particular((S.One, x, S.Zero, S.Zero), x) == 0
    # y = 2 x: 2 = 8 x**3 - 8 x**3 + 2
    assert abel_first_particular((S.One, S.Zero, S.Zero, 2 - 8 * x**3), x) == 2 * x
    assert abel_first_particular((S.One, S.Zero, S.Zero, exp(x**2)), x) is None


def test_abel_first_to_second():
    # y' = y**3 + x y**2: y = 1/w gives w w' = -x w - 1
    assert abel_first_to_second((S.One, x, S.Zero, S.Zero), S.Zero) == (0, 0, -x, -1)


def test_exponential_form():
    assert _exponential_form(a * cos(lam * x), x) is not None
    assert _exponential_form(exp(x) + exp(2 * x), x) is None
    assert _exponential_form(x * exp(x), x) is None


def test_abel_exchanged_curve():
    C1 = symbols("C1")
    # y y' = y exp(x) + 1
    curve = abel_exchanged_curve((S.Zero, S.Zero, exp(x), S.One), x, C1, integrate)
    assert curve is not None
    assert curve_satisfies(y.diff(x) - exp(x) - 1 / y, curve, x, y, 1)
    # f0 not constant, f2 != 0
    assert abel_exchanged_curve((S.Zero, S.Zero, exp(x), x), x, C1, integrate) is None
    assert abel_exchanged_curve((S.Zero, S.One, exp(x), S.One), x, C1, integrate) is None


def test_abel_first_constant_invariant():
    # y' = y**3 + y + exp(3 x): u = exp(x), Phi = 1
    C1 = symbols("C1")
    coefficients = (S.One, S.Zero, S.One, exp(3 * x))
    solution = abel_first_solution(coefficients, x, y, C1, integrate)
    assert solution is not None
    assert residual(y.diff(x) - y**3 - y - exp(3 * x), solution, 1)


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


def test_linear_coefficients():
    w0, w1, w2 = symbols("w0 w1 w2")
    assert linear_coefficients(-a * w1 - x * w0 + exp(x), [w0, w1]) == ([x, a], exp(x))
    assert linear_coefficients(-w2 + w0, [w0, w1, w2]) == ([-1, 0, 1], 0)
    assert linear_coefficients(w0 * w1, [w0, w1]) is None


def test_exponential_solution():
    # y(3) - a**3 y = 0: y = exp(a x); y(3) = x y has none (Airy type)
    assert exponential_solution([-(a**3), S.Zero, S.Zero], x) == a
    assert exponential_solution([-x, S.Zero, S.Zero], x) is None


def test_linear_third_order_inhomogeneous():
    # y(3) - y(1) = x: reduction of order carries the right-hand side
    C = symbols("C1:4")
    ode = y.diff(x, 3) - y.diff(x) - x
    solution = linear_solution([S.Zero, -S.One, S.Zero], x, x, y, C, integrate)
    assert solution is not None
    assert len(constants(solution)) == 3
    assert residual(ode, solution, 3)


def test_linear_second_inhomogeneous():
    # y'' - y = x: y1 = exp(x) from w0 = 1, then variation of the constants
    C1, C2 = symbols("C1 C2")
    ode = y.diff(x, 2) - y - x
    solution = linear_second_solution((S.Zero, -S.One, x), x, y, (C1, C2), integrate)
    assert solution is not None
    assert residual(ode, solution, 2)


def test_linear_second_no_particular_solution():
    # Airy: y'' = x y, w' = x - w**2 has no elementary solution
    C1, C2 = symbols("C1 C2")
    assert linear_second_solution((S.Zero, -x, S.Zero), x, y, (C1, C2), integrate) is None


@pytest.mark.parametrize("number", ["2.1.2.1", "2.1.8.23", "2.1.9.31", "2.1.3.75"])
def test_integrate_ode_linear(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 2
    assert residual(ode, solution, 2)


@pytest.mark.parametrize("number", ["3.1.2.1", "3.1.9.34", "3.1.9.62", "4.1.2.31", "4.1.6.42"])
def test_integrate_ode_linear_higher(number):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == order
    assert residual(ode, solution, order)


@pytest.mark.parametrize(
    "I",
    [
        a * x**n,  # Bessel
        a * x + b,  # Airy, shifted
        a * x**2 + b * x + c,  # Weber, shifted
        a * x**n + c / x**2,
        a * x ** (2 * n - 2) + b * x ** (n - 2) + c / x**2,  # Whittaker
        a * exp(2 * x) + c,
        a * exp(4 * b * x) + c * exp(2 * b * x) + n,
        a / x + b,  # 2 mu = 1: M and W
        a - x**2 / 4,
    ],
)
def test_normal_form_solutions(I):
    """Two solutions of u'' + I u = 0, independent: the Wronskian is not 0."""
    u1, u2 = normal_form_solutions(I, x)
    point = {x: Rational(37, 30), a: Rational(11, 7), b: Rational(5, 13), c: Rational(-3, 7)}
    point[n] = Rational(7, 5)
    for u in (u1, u2):
        value = complex((u.diff(x, 2) + I * u).subs(point).evalf(30))
        assert abs(value) < 1e-15 * max(1, abs(complex(u.subs(point).evalf(30))))
    assert abs(complex((u1 * u2.diff(x) - u1.diff(x) * u2).subs(point).evalf(30))) > 1e-10


def test_normal_form_of_no_such_form():
    assert normal_form_solutions(x**3 + x, x) is None


@pytest.mark.parametrize("number", ["2.1.2.4", "2.1.2.7", "2.1.2.19", "2.1.2.62", "2.1.3.1"])
def test_integrate_ode_linear_special(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 2
    assert residual(ode, solution, 2)


def test_gauss_solutions_legendre_degenerate():
    """Legendre's equation of degree 1/2: c = 1 at both singular points, the
    second 2F1 solution at x1 coincides with the first; s = x**2 (symmetric
    about 0) gives two."""
    P, Q = 2 * x / (x**2 - 1), -S(3) / 4 / (x**2 - 1)
    solutions = gauss_solutions(P, Q, x)
    assert solutions is not None
    for u in solutions:
        assert abs((u.diff(x, 2) + P * u.diff(x) + Q * u).subs(x, Rational(1, 3)).evalf()) < 1e-20


def test_gauss_solutions_not_fuchsian():
    # an irregular singular point at infinity
    assert gauss_solutions(S.Zero, -x / (x**2 - 1), x) is None


@pytest.mark.parametrize("number", ["2.1.2.157", "2.1.2.164", "2.1.2.216"])
def test_integrate_ode_gauss(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 2
    assert residual(ode, solution, 2)


def test_changed_variables_mixed():
    # trigonometric and hyperbolic functions together: no candidate
    assert not list(changed_variables((sin(x), sinh(x), S.Zero), x, symbols("t")))


def test_changed_variables_no_common_argument():
    # sin(x) and sin(x**2): no argument c x
    assert not list(changed_variables((sin(x), sin(x**2), S.Zero), x, symbols("t")))


def test_changed_variable_solution_multiple_argument():
    """y'' + tan(x) y' - cos(x)**2 y = 0 with sin(2 x)/(2 cos(x)**2) for
    tan(x): t = sin(x), y_tt = y, y = C1 exp(sin x) + C2 exp(-sin x)."""
    P = sin(2 * x) / (2 * cos(x) ** 2)
    c1, c2 = symbols("C1 C2")
    solution = changed_variable_solution((P, -(cos(x) ** 2), S.Zero), x, y, (c1, c2), integrate)
    ode = y.diff(x, 2) + P * y.diff(x) - cos(x) ** 2 * y
    assert residual(ode, solution, 2)


@pytest.mark.parametrize(
    "number",
    ["2.1.4.6", "2.1.4.22", "2.1.4.24", "2.1.4.51", "2.1.6.21", "2.1.6.53", "2.1.6.82", "3.1.6.79"],
)
def test_integrate_ode_changed_variable(number):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == order
    assert residual(ode, solution, order)


@pytest.mark.parametrize("number", ["2.1.4.9", "2.1.6.29"])
def test_integrate_ode_mathieu(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 2
    assert residual(ode, solution, 2)


def test_in_mathieu():
    # a + b sin(3 x): z = 3 x/2 + pi/4
    I = a + b * sin(3 * x)
    for u in _in_mathieu(I, x):
        assert (u.diff(x, 2) + I * u).simplify() == 0
    # two different exponents
    assert _in_mathieu(a + exp(x) + exp(-2 * x), x) is None
    assert _in_mathieu(x * cos(x), x) is None


@pytest.mark.parametrize(
    "number",
    [
        # exact
        "1.4.2.1",
        # mu(y), mu(x - y) with exp(a/(x - y)), mu(x + y), mu(x**2 - y**2)
        "1.4.2.2",
        "1.4.3.2",
        "1.4.3.19",
        "1.4.5.2",
    ],
)
def test_integrate_ode_integrating_factor(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)


def test_integrating_factor():
    w = symbols("w")
    # (w**2 + x**2) w' + 2 x w = 0 is exact
    assert integrating_factor(-2 * x * w, -(w**2 + x**2), x, w, integrate) == (1, x)
    # y dx - x dy: mu = 1/x**2 (in x, the first variable tried)
    mu, z = integrating_factor(w, -x, x, w, integrate)
    assert ((mu * w).diff(w) - (-mu * x).diff(x)).simplify() == 0
    assert z == x
    # none of the variables: (x**3 + w) dx + x w**3 dw
    assert integrating_factor(x**3 + w * x**2 + w, x * w**3 + x, x, w, integrate) is None


def test_exact_solution():
    C1, w = symbols("C1 w")
    assert exact_solution(x / w, x, w, y, C1, integrate) is not None
    # no integrating factor
    assert exact_solution(x**3 + w**3 * x**2 + w, x, w, y, C1, integrate) is None


@pytest.mark.parametrize(
    "number",
    [
        # x as a function of y - 2 x (Abel, second kind), of y + 3 x (Riccati), of y
        "1.4.2.10",
        "1.4.5.5",
        "1.4.5.19",
    ],
)
def test_integrate_ode_invariant_line(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 1
    assert residual(ode, solution, 1)


def test_invariant_lines():
    w = symbols("w")
    # w' = w, x' = 1: no line w - k x - c except w = 0
    assert invariant_lines(w, S.One, x, w) == [w]
    # not polynomial, degree 4
    assert invariant_lines(w / x, S.One, x, w) is None
    assert invariant_lines(w**4, S.One, x, w) is None


@pytest.mark.parametrize(
    "number",
    [
        # linear in w = y**2: w'''' = 2 a x**n, repeated integrals, arbitrary f
        "4.2.1.45",
        "3.4.3.41",
        "3.5.3.29",
    ],
)
def test_integrate_ode_by_square(number):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (solution,) = integrate_ode(ode, y, x)
    assert solution.lhs == y**2
    assert len(constants(solution)) == order
    assert residual(ode, solution, order)


@pytest.mark.parametrize("number", ["2.6.2.3", "2.5.2.28"])
def test_integrate_ode_by_exchange(number):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (solution,) = integrate_ode(ode, y, x)
    assert solution.lhs in (x, x**2)
    assert len(constants(solution)) == order
    assert residual(ode, solution, order)


@pytest.mark.parametrize("number", ["3.1.2.57", "3.1.9.52"])
def test_integrate_ode_second_exponential(number):
    # third order linear, the reduced second-order equation solved by the
    # particular solution a second exponential solution gives
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 3
    assert residual(ode, solution, 3)


@pytest.mark.parametrize("number", ["4.1.2.1", "4.1.2.6", "5.1.2.1"])
def test_integrate_ode_characteristic(number):
    # constant coefficients (y'''' + a y = 0, y^(6) + a y = 0) and Euler's equation
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (solution,) = integrate_ode(ode, y, x)
    assert not solution.has(Integral)
    assert len(constants(solution)) == order
    assert residual(ode, solution, order)


@pytest.mark.parametrize("number", ["2.1.2.189", "3.4.1.48", "3.4.1.61"])
def test_by_first_integral(number):
    # exact ODEs: a first integral F = C1, then the ODE of lower order
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    solutions = _by_first_integral(ode, y, x)
    assert solutions
    for solution in solutions:
        assert len(constants(solution)) == order
        assert residual(ode, solution, order)


def test_linear_basis_by_right_factors():
    # PZ 4.1.2.49: x y^(4) + 4 y^(3) + a x y = 0, y = exp(k x)/x, k**4 = -a
    a = symbols("a")
    C = symbols("C1:5")
    solution = linear_solution([a, S.Zero, S.Zero, 4 / x], S.Zero, x, y, C, integrate)
    assert not solution.rhs.has(Integral)
    for c in C:
        b = solution.rhs.coeff(c)
        assert b != 0
        assert simplify(x * b.diff(x, 4) + 4 * b.diff(x, 3) + a * x * b) == 0


@pytest.mark.parametrize(
    "P, Q, w",
    [
        # handbook 2.1.9.8, 2.1.2.51, 2.1.6.40, 2.1.8.86: K = f(x), x**n, cos(x)**m, cos(k x)**n
        (F, -(a * x + 1) * F / x - a * (a * x + 2) / x, a + 1 / x),
        (a * x**n + 2 * b, a * b * x**n - a * x ** (n - 1) + b**2, 1 / x - b),
        (
            a * x ** (n - 1) + b * cos(x) ** m,
            (b * (a * x**n - 1) * cos(x) ** m + a * n * x ** (n - 1)) / x,
            (1 - a * x**n) / x,
        ),
        # f only in P: y = 1
        (F, S.Zero, S.Zero),
        # the coefficients of f have no common solution
        (F, F + 1, None),
        (S.One, F, None),
    ],
)
def test_kernel_particular(P, Q, w):
    found = kernel_particular(P, Q, x)
    if w is None:
        assert found is None
    else:
        assert simplify(found - w) == 0


@pytest.mark.parametrize(
    "coefficients, order",
    [
        # handbook 3.1.9.35: (D + f)(D**2 + a x**n)
        ([a * x ** (n - 1) * (x * F + n), a * x**n, F], 2),
        # 3.1.4.70: K = x**n, M with tanh(x)
        (
            [
                a * x**n * (2 * tanh(x) ** 2 - 1) + 2 * tanh(x),
                -2 * a * x**n * tanh(x) - 3,
                a * x**n,
            ],
            2,
        ),
        # 3.1.9.53: one solution free of f, a x**2 + b x + c
        ([-2 * a * F, S.Zero, (a * x**2 + b * x + c) * F], 1),
        # 4.1.6.20: (D**2 + f - a)(D**2 + a)
        ([a * (F - a), S.Zero, F, S.Zero], 2),
        # f D**3 + 1: no solution free of f
        ([1 / F, S.Zero, S.Zero], None),
        # no function in the coefficients
        ([S.One, x, x**2], None),
    ],
)
def test_kernel_factor(coefficients, order):
    factors = kernel_factor(coefficients, x)
    if order is None:
        assert factors is None
        return
    Q, M = factors
    assert len(M) - 1 == order
    assert len(Q) - 1 == len(coefficients) - order
    assert not any(e.has(F) for e in M)
    assert _divided([*coefficients, S.One], M, x)[1] == []


@pytest.mark.parametrize("number", ["3.1.9.35", "3.1.4.70", "3.1.8.73"])
def test_integrate_ode_kernel_factor(number):
    """Variation of the constants with Bessel functions; a second-order factor;
    several integrals, each the same in all places of the solution."""
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 3
    assert residual(ode, solution, 3)


def test_kernel_left_factor():
    """(D**2 + b)(D + f): f only in the right factor (the adjoint of 3.1.9)."""
    a0, a1 = F.diff(x, 2) + b * F, 2 * F.diff(x) + b
    assert kernel_factor([a0, a1, F], x) is None
    Q, M = kernel_left_factor([a0, a1, F], x)
    assert [simplify(e) for e in Q] == [b, 0, 1]
    assert [simplify(e) for e in M] == [F, 1]


@pytest.mark.parametrize(
    "P, Q",
    [
        # t = int dx/f, constant coefficients
        (F.diff(x) / F, a**2 / F**2),
        # t = int f dx
        (-F.diff(x) / F, a**2 * F**2),
        # t = f, Bessel's equation (handbook 2.1.9.88 in normal form)
        (
            F.diff(x) / F - F.diff(x, 2) / F.diff(x),
            F.diff(x) ** 2 * (1 - a**2 / F**2),
        ),
    ],
)
def test_function_variable_solutions(P, Q):
    assert function_variable_solutions(P, Q, x) is not None


def test_function_variable_solutions_none():
    """y'' + f y = 0 (handbook 2.1.10.24) has no solution for arbitrary f."""
    assert function_variable_solutions(S.Zero, F, x) is None


@pytest.mark.parametrize(
    "number",
    [
        # left factor free of f; y = f; t = int f dx, int dx/f, f
        "2.1.9.64",
        "2.1.9.83",
        "2.1.9.76",
        "2.1.9.84",
        "2.1.9.88",
        # Whittaker functions, x**(2 n) and x**(n - 1) together
        "2.1.9.59",
        # t = log(x), atan(x), exp(lam x), x**n, 1/x (Mathieu)
        "2.1.5.7",
        "2.1.7.62",
        "2.1.3.6",
        "2.1.2.122",
        "2.1.6.18",
        # t = (a exp(lam x) + b)/(c exp(lam x) + d)
        "2.1.3.47",
        # t = coth(lam x), tanh(3 a x), sin(x)**2
        "2.1.4.44",
        "2.1.4.23",
        "2.1.6.122",
        # y = the leading coefficient; w = a x log(x)
        "2.1.3.78",
        "2.1.5.1",
    ],
)
def test_integrate_ode_arbitrary_function(number):
    ode = BY_NUMBER[number].parsed()
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == 2
    assert residual(ode, solution, 2)


def test_symmetric_power():
    """u**2 for u'' + P u' + Q u = 0; not with another coefficient of y."""
    P, Q = a / x, b * x**n
    third = [4 * P * Q + 2 * Q.diff(x), 2 * P**2 + P.diff(x) + 4 * Q, 3 * P]
    b0, b1 = symmetric_power(third, x)
    assert simplify(b0 - Q) == 0 and simplify(b1 - P) == 0
    assert symmetric_power([third[0] + 1, *third[1:]], x) is None


@pytest.mark.parametrize(
    "coefficients",
    [
        # exponents 0, 1, 2 and steps of 1: logarithms (y^(3) = y/x**2)
        [-1 / x**2, S.Zero, S.Zero],
        # three powers of x
        [S.One, x, x**3],
        # no powers of x
        [exp(x), S.Zero, S.Zero],
    ],
)
def test_no_hypergeometric_solutions(coefficients):
    assert hypergeometric_solutions(coefficients, S.Zero, x) is None


@pytest.mark.parametrize(
    "number",
    [
        # symmetric squares: Airy, Mathieu, Legendre functions
        "3.1.2.28",
        "3.1.4.54",
        "3.1.6.76",
        # products of three
        "4.1.3.11",
        # pFq: a symbolic power, right-hand sides, in 1/x
        "3.1.2.7",
        # the particular solution a series and a single power
        "3.1.2.127",
        "3.1.2.126",
        "3.1.2.157",
        "3.1.2.17",
        "4.1.2.3",
    ],
)
def test_integrate_ode_special_higher_order(number):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    (solution,) = integrate_ode(ode, y, x)
    assert len(constants(solution)) == order
    assert residual(ode, solution, order)
