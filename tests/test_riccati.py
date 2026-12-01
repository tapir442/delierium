"""Partial Riccati-like systems (Schwarz, Theorem 2.25, (2.58) - (2.60))."""

from sympy import Function, simplify, symbols

from delierium.riccati import riccati_second_order, riccati_system

x, y, z = symbols("x y z")


def _check(solution, f, g):
    assert simplify(solution.diff(x) - f.subs(z, solution)) == 0
    assert simplify(solution.diff(y) - g.subs(z, solution)) == 0


def test_general_solution_with_constant():
    """z = 1/(x + y) + p: the constant C(y) of 1/(x + C) is y + const."""
    f, g = -(z**2), -(z**2)
    (solution,) = riccati_system(f, g, z, x, y, limit=1)
    _check(solution, f, g)


def test_sympy_wrong_general_solution():
    """SymPy 1.14's general solution of z' = -z**2 - 1/(4 x**2) is wrong; the
    particular one z = 1/(2x) is found."""
    f = -(z**2) - 1 / (4 * x**2)
    assert riccati_system(f, 0, z, x, y) == [1 / (2 * x)]


def test_exchanged_variables():
    """No z**2 in the x-equation: solved in y first."""
    f, g = -z / x, -(z**2) - z / y
    for solution in riccati_system(f, g, z, x, y):
        _check(solution, f, g)
    assert riccati_system(f, g, z, x, y)


def test_linear():
    f, g = z + 1, 2 * (z + 1)
    (solution,) = riccati_system(f, g, z, x, y)
    _check(solution, f, g)


def test_no_rational_solution():
    """z_x = -z**2 - x has Airy solutions only."""
    assert not riccati_system(-(z**2) - x, 0, z, x, y)


def test_second_order():
    """z = log(x) + log(y): z_xx + z_x**2 = 0, z_y - 1/y = 0."""
    for zx, zy in riccati_second_order(0, 0, 0, -1 / y, x, y):
        assert simplify(zx.diff(x) + zx**2) == 0
        assert simplify(zy - 1 / y) == 0
        assert simplify(zx.diff(y) - zy.diff(x)) == 0


def test_constant_coefficients():
    """SymPy 1.14's solve_riccati fails on symbolic constants (sqrt(w**2)); the
    roots are taken; a parameter named like riccati_second_order's unknown."""
    w, theta, u = symbols("w theta u")
    assert riccati_second_order(0, -(w**2), 0, 1 / u, theta, u)


def test_undetermined_function():
    """Coefficients with f(x): no rational solutions, no exception."""
    f = Function("f")(x)
    assert riccati_system(-(z**2) - f, 0, z, x, y) == []


def test_parameter_in_residues():
    """SymPy's solve_riccati misses z = (a - 1)/x of z' = z**2/2 + (1 - a**2)/(2 x**2)."""
    a = symbols("a")
    solutions = riccati_system(z**2 / 2 + (1 - a**2) / (2 * x**2), 0, z, x, y)
    assert solutions
    for s in solutions:
        _check(s, z**2 / 2 + (1 - a**2) / (2 * x**2), 0 * z)
