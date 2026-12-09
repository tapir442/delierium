"""Canonical forms of second order ODEs (#13): Schwarz, Algorithmic Lie
Theory for Solving Ordinary Differential Equations, chapter 6."""

import pytest
from sympy import (
    Derivative,
    Function,
    Rational,
    Symbol,
    exp,
    expand_power_base,
    powdenest,
    powsimp,
    simplify,
    solve,
)

from delierium.canonical_forms import _is_canonical, _is_canonical_riccati, canonical_form

from .symmetry_catalog import CATALOG
from .test_symmetry_classes import EXPECTED

u = Symbol("u")
v = Function("v")(u)
A, B, U = Symbol("A"), Symbol("B", positive=True), Symbol("U", positive=True)


def _entry(name):
    return next(e for e in CATALOG if e.name == name)


def _canonical(name):
    entry = _entry(name)
    _, dep = entry.variables()
    return canonical_form(entry.parsed_equations()[0], dep[0])


def _has_canonical_shape(c) -> bool:
    """S^2_1: v'' + r(u, v') = 0, free of v; S^2_{2,2}: u v'' + r(v') = 0."""
    equation = c.equation.subs({Derivative(v, (u, 2)): A, Derivative(v, u): B})
    if equation.has(v):
        return False
    if c.symmetry_class in ("S^2_1", "S^2_{2,1}"):  # S^2_{2,1}: v'' + r(v') = 0
        return c.symmetry_class == "S^2_1" or not equation.has(u)
    (second,) = solve(equation, A)
    r = (u * second).subs(u, U)
    r = simplify(powsimp(powdenest(expand_power_base(r, force=True), force=True), force=True))
    return not r.has(U)


def test_schwarz_example_6_5():
    """Kamke 6.90: S^2_1; Schwarz's sigma = x**2 y, rho = log(x) is another choice."""
    c = _canonical("Kamke 6.90")
    assert c.symmetry_class == "S^2_1"
    assert _has_canonical_shape(c)


def test_schwarz_example_6_8():
    """Kamke 6.227: sigma = log(x), rho = log(y), v'' + v' (v' + 1)**2/(v' - 1) = 0."""
    c = _canonical("Kamke 6.227")
    assert (c.symmetry_class, str(c.sigma), str(c.rho)) == ("S^2_{2,1}", "log(x)", "log(y)")
    w = Derivative(v, u)
    assert simplify(c.equation - ((w - 1) * Derivative(v, (u, 2)) + w * (w + 1) ** 2)) == 0


def test_schwarz_example_6_9():
    """Kamke 6.159: sigma = 1/sqrt(y), rho = x, u v'' - 3/2 v' (v'**2 - 1) = 0."""
    c = _canonical("Kamke 6.159")
    assert (c.symmetry_class, str(c.sigma), str(c.rho)) == ("S^2_{2,2}", "1/sqrt(y)", "x")
    assert (
        simplify(
            c.equation
            / (u * Derivative(v, (u, 2)) - 3 * Derivative(v, u) * (Derivative(v, u) ** 2 - 1) / 2)
        )
        == 2
    )


def test_s22_without_c1_d2():
    """Kamke 6.174, x d/dx and x log(x) d/dx + y d/dy (c1 = d2, (6.8)): rho = log(x),
    not the constant rho1 * x = 1 (#217)."""
    c = _canonical("Kamke 6.174")
    assert (c.symmetry_class, str(c.sigma), str(c.rho)) == ("S^2_{2,2}", "y", "log(x)")


def test_not_implemented():
    """The solver finds no solution of the linear system for w (_projective)."""
    with pytest.raises(NotImplementedError, match="v'' = 0"):
        _canonical("Kamke 6.93")


# canonical_coordinates (#42) finds no s for (a x**2 + 2 b x + c) d/dx + ...; the solver
# finds no solutions of (6.3) (log(x**2 + y**2), atan(y/x)); over 5 minutes
FAILING = {
    "6.156": "no canonical coordinate",
    "6.219": "no canonical coordinate",
    "6.228": "(6.3): log(x**2 + y**2), atan(y/x) not found",
}
SLOW = {"6.97", "6.245"}


def _entries():
    for number, classes in EXPECTED.items():
        if classes in ("S^2_1", "S^2_{2,1}", "S^2_{2,2}") and number not in SLOW:
            marks = (
                [pytest.mark.xfail(raises=NotImplementedError, reason=FAILING[number])]
                if number in FAILING
                else []
            )
            yield pytest.param(f"Kamke {number}", marks=marks, id=f"Kamke {number}")


@pytest.mark.slow
@pytest.mark.parametrize("name", list(_entries()))
def test_appendix_e(name):
    assert _has_canonical_shape(_canonical(name))


def test_schwarz_example_6_12():
    """Schwarz Example 5.15, second equation: sigma = 2x + y, rho = 3x + y, v'' + v'**4 = 0."""
    c = _canonical("Schwarz Example 5.15, second equation")
    assert (c.symmetry_class, c.sigma, c.rho) == (
        "S^2_{3,3}",
        2 * Symbol("x") + Symbol("y"),
        3 * Symbol("x") + Symbol("y"),
    )
    assert c.equation == Derivative(v, (u, 2)) + Derivative(v, u) ** 4


def test_schwarz_example_6_13():
    """Schwarz Example 5.16: sigma = x**2, rho = x + y**2 up to a factor; (6.31) needs the
    opposite sign of the coefficient of rho_y and sigma_y."""
    c = _canonical("Schwarz Example 5.16, (5.33)")
    x, y = Symbol("x"), Symbol("y")
    assert (c.symmetry_class, c.sigma, c.rho) == ("S^2_{3,4}", x**2 / 2, (x + y**2) / 2)


THREE = {
    "S^2_{3,3}": [
        "Schwarz Example 5.15, (5.32)",
        "Schwarz Example 5.17",
        "Bluman-Anco Exercise 3.3-3: y'' = a y'**k",
        "Kamke 6.71",
        "Kamke 6.244",
        "CRC 3, 8.2.2, L3;6: y'' = C y'**((a - 2)/(a - 1))",
        "CRC 3, 8.2.2, L3;6 (Mahomed): x y'' = (a - 1) y' + C y'**((2 a - 1)/(a - 1))",
    ],
    "S^2_{3,4}": [
        "Bluman-Anco Exercise 3.3-4: y'' = exp(-y')",
        "CRC 3, 8.2.2, L3;3: y'' = C exp(-y')",
        "CRC 3, 8.2.2, L3;3 (Mahomed): x y'' = -1 + C exp(-y')",
    ],
}


@pytest.mark.parametrize(("cls", "name"), [(k, n) for k, names in THREE.items() for n in names])
def test_three_parameters(cls, name):
    c = _canonical(name)
    assert c.symmetry_class == cls
    if cls == "S^2_{3,4}":
        assert _is_canonical(c.equation, v, None)


@pytest.mark.xfail(raises=NotImplementedError, reason="complex c: a complex transformation")
def test_complex_c():
    _canonical("CRC 3, 8.2.2, L3;7: y'' = C (1 + y'**2)**(3/2) exp(b atan(y'))")


RICCATI = {
    "S^2_{3,1}": [
        "Schwarz Example 5.13",
        "CRC 3, 8.2.2, L3;8 III: x y'' = y' - y'**3 + C (1 - y'**2)**(3/2)",
        "CRC 3, 8.2.2, L3;8 III (Lie): y'' + 2 (y' + C y'**(3/2) + y'**2)/(x - y) = 0",
        # a complex transformation: sigma = y - I x, rho = y + I x
        "CRC 3, 8.2.2, L3;8 II: x y'' = y' + y'**3 + C (1 + y'**2)**(3/2)",
    ],
    "S^2_{3,2}": [
        f"Kamke {n}"
        for n in ("6.81", "6.133", "6.138", "6.158", "6.162", "6.163", "6.183", "6.209")
    ]
    + [
        "CRC 3, 8.2.2, L3;8 I: x y'' = C y'**3 - y'/2",
        # constant coefficients in the Riccati system, a parameter named w
        "CRC 3, 9.1.1.2: u'' - w**2 u = A/u**3",
        "Nucci, Sanchini (42): a = 2 c, h = 3 c/2",
    ],
}


@pytest.mark.parametrize(("cls", "name"), [(k, n) for k, names in RICCATI.items() for n in names])
def test_riccati_classes(cls, name):
    """Theorems 6.10, 6.11: Appendix E (S^2_{3,2}: all of Schwarz's Kamke equations but
    6.57 and 6.244, which belong to other classes) and the sl(2) realizations."""
    c = _canonical(name)
    assert c.symmetry_class == cls
    assert _is_canonical_riccati(c.equation, v, cls)


def test_schwarz_example_6_10():
    """Schwarz's sigma = x y, rho = 2/x; here x and y are exchanged."""
    c = _canonical("Schwarz Example 5.13")
    x, y = Symbol("x"), Symbol("y")
    assert (c.sigma, c.rho) == (x, 2 / (x * y))


def test_schwarz_example_6_11():
    """Kamke 6.133: v**3 v'' + 1 = 0."""
    c = _canonical("Kamke 6.133")
    assert c.equation == v**3 * Derivative(v, (u, 2)) + 1


# delierium's solver finds fewer than three solutions of the linear system for w, and
# the reduction of order (a partial Riccati system) none with rational ratio h_y/h_x
PROJECTIVE_FAILING = {
    "6.93 6.135 6.185 6.194 6.195 6.206": "no solution found",
    "6.99 6.186 6.208": "one solution found",
    "6.182 6.184": "the transformation is not solved for x and y",
}
PROJECTIVE_SLOW = {"6.128", "6.178", "6.214"}  # over 3 minutes


def _projective_entries():
    failing = {n: reason for k, reason in PROJECTIVE_FAILING.items() for n in k.split()}
    for number, cls in EXPECTED.items():
        if cls == "S^2_8" and number not in PROJECTIVE_SLOW:
            marks = (
                [pytest.mark.xfail(raises=NotImplementedError, reason=failing[number])]
                if number in failing
                else []
            )
            yield pytest.param(f"Kamke {number}", marks=marks, id=f"Kamke {number}")


@pytest.mark.slow
@pytest.mark.parametrize("name", list(_projective_entries()))
def test_projective(name):
    """Theorem 6.14: v'' = 0."""
    c = _canonical(name)
    assert c.symmetry_class == "S^2_8"
    assert c.equation == Derivative(v, (u, 2))


def test_schwarz_example_6_14():
    """Kamke 6.180: sigma = x, rho = y/(x (y - 1))."""
    c = _canonical("Kamke 6.180")
    x, y = Symbol("x"), Symbol("y")
    assert (c.sigma, c.rho, c.equation) == (x, y / (x * (y - 1)), Derivative(v, (u, 2)))


def _y_equation(expression):
    """expression in p = y', q = y'' as an equation in y(x)."""
    x = Symbol("x")
    y = Function("y")(x)
    p, q = Symbol("p"), Symbol("q")
    return expression.subs({q: Derivative(y, (x, 2)), p: Derivative(y, x)}), y


def test_j37_s33():
    """Theorem 6.12 b), J3,7: v'' + v'**4 = 0 transformed by u = x + y, v = x + 3y/2."""
    p, q = Symbol("p"), Symbol("q")
    c = canonical_form(*_y_equation((2 * p - 3) * q - 8 * (p - 1) ** 4))
    assert c.symmetry_class == "S^2_{3,3}"
    assert c.equation == Derivative(v, (u, 2)) + 2 * Derivative(v, u) ** 4


def test_j37_s34():
    """Theorem 6.13 b), J3,7: v'' - a exp(-v') = 0 (a = -e**2)."""
    p, q = Symbol("p"), Symbol("q")
    c = canonical_form(*_y_equation((p - 1) ** 3 * exp(p / (p - 1)) + q))
    assert c.symmetry_class == "S^2_{3,4}"
    assert _is_canonical(c.equation, v, None)


def _third_order_shape(c) -> bool:
    """Theorem 6.16: S^3_1: v''' + r(u, v', v'') = 0 (free of v); S^3_{2,1}: also free of
    u; S^3_{2,2}: u**2 v''' + r(u v'', v') = 0 (invariant under u -> l u, v -> l v)."""
    e = c.equation
    w1, w2, w3, lam = Symbol("w1"), Symbol("w2"), Symbol("w3"), Symbol("lam", positive=True)
    e = e.subs({Derivative(v, (u, 3)): w3, Derivative(v, (u, 2)): w2, Derivative(v, u): w1})
    if e.has(v):
        return False
    if c.symmetry_class == "S^3_{2,1}":
        return not e.has(u)
    if c.symmetry_class == "S^3_{2,2}":
        scaled = e.subs({u: lam * u, w2: w2 / lam, w3: w3 / lam**2}, simultaneous=True)
        return simplify(scaled / e).free_symbols <= {lam}
    return True


@pytest.mark.parametrize(
    "number", [n for n, k in EXPECTED.items() if k in ("S^3_1", "S^3_{2,1}", "S^3_{2,2}")]
)
def test_third_order_one_two_parameters(number):
    """Theorem 6.16; Theorems 6.7 - 6.9 apply (Schwarz, p. 281). Kamke 7.7 is Example 6.18:
    sigma = 1/y, rho = x."""
    c = _canonical(f"Kamke {number}")
    assert c.symmetry_class == EXPECTED[number]
    assert _third_order_shape(c)


# inhomogeneous: the particular solution needed for rho is not elementary (Airy)
LINEAR_FAILING = {"3.2", "3.34"}


def _linear_entries():
    for number, cls in EXPECTED.items():
        if cls == "S^3_{4,5}":
            marks = (
                [pytest.mark.xfail(raises=NotImplementedError, reason="no particular solution")]
                if number in LINEAR_FAILING
                else []
            )
            yield pytest.param(f"Kamke {number}", marks=marks, id=f"Kamke {number}")


@pytest.mark.slow
@pytest.mark.parametrize("name", list(_linear_entries()))
def test_linear_third_order(name):
    """Theorem 6.31 a): v''' + P(u) v' + Q(u) v = 0 (checked in canonical_form)."""
    assert _canonical(name).symmetry_class == "S^3_{4,5}"


def test_kamke_3_30():
    """v''' - a u v = 0 from rho = x y."""
    c = _canonical("Kamke 3.30")
    x, y, a = Symbol("x"), Symbol("y"), Symbol("a")
    assert (c.sigma, c.rho, c.equation) == (x, x * y, Derivative(v, (u, 3)) - a * u * v)


# S as a rational solution of (6.87) does not exist (Airy, Bessel)
SEVEN_FAILING = {"3.6", "3.57", "3.61"}


@pytest.mark.parametrize(
    "number",
    [
        pytest.param(
            n,
            marks=[pytest.mark.xfail(raises=NotImplementedError, reason="S not rational")]
            if n in SEVEN_FAILING
            else [],
        )
        for n, k in EXPECTED.items()
        if k == "S^3_7"
    ],
)
def test_seven(number):
    """Theorem 6.33: v''' = 0; Kamke 7.8 is Example 6.37."""
    c = _canonical(f"Kamke {number}")
    assert (c.symmetry_class, c.equation) == ("S^3_7", Derivative(v, (u, 3)))


def test_schwarz_example_6_38():
    """Example 5.49, Theorem 6.33 a)."""
    c = _canonical("Schwarz Example 5.49")
    assert (c.symmetry_class, c.equation) == ("S^3_7", Derivative(v, (u, 3)))


def test_schwarz_example_6_39():
    """Example 5.50, Theorem 6.33 b) (sigma_x = 0): Schwarz's sigma = 1/y, rho = y e**x/x."""
    x = Symbol("x")
    y = Function("y")(x)
    p1, p2, p3 = y.diff(x), y.diff(x, 2), y.diff(x, 3)
    ode = (
        p3 * p1
        - 3 * p2**2
        + 9 / y * p2 * p1**2
        + (3 * x**2 - 6 * x + 6) / (x * (x - 1)) * p2 * p1
        - 6 * x / (y**3 * (x - 1)) * p1**5
        - 18 / y**2 * p1**4
        - (9 * x**2 - 18 * x + 18) / (x * y * (x - 1)) * p1**3
        - (x**3 - 3 * x**2 + 6 * x - 6) / (x**2 * (x - 1)) * p1**2
    )
    c = canonical_form(ode, y)
    assert (c.symmetry_class, c.equation) == ("S^3_7", Derivative(v, (u, 3)))


def _schwarzian(c) -> bool:
    w1, w2 = Symbol("w1", positive=True), Symbol("w2")
    e = c.equation.subs(Derivative(v, (u, 3)), 3 * w2**2 / (2 * w1))
    return simplify(e.subs(Derivative(v, (u, 2)), w2).subs(Derivative(v, u), w1)) == 0


@pytest.mark.parametrize("number", [n for n, k in EXPECTED.items() if k == "S^3_6"])
def test_six(number):
    """Theorem 6.29: v' v''' - 3/2 v''**2 = 0; Kamke 7.11 needs a complex transformation."""
    c = _canonical(f"Kamke {number}")
    assert c.symmetry_class == "S^3_6"
    assert _schwarzian(c)


def test_schwarz_example_6_30():
    """Example 5.41, Theorem 6.29 a)."""
    x = Symbol("x")
    y = Function("y")(x)
    p1, p2, p3 = y.diff(x), y.diff(x, 2), y.diff(x, 3)
    ode = (
        2 * x**3 * p3 * p1**2 * y
        - 2 * x * p3 * y**3
        - 6 * x**3 * p2**2 * p1 * y
        + 6 * x**3 * p2 * p1**3
        - 6 * x**2 * p2 * p1**2 * y
        + 6 * x * p2 * p1 * y**2
        - 6 * p2 * y**3
        + 6 * x**2 * p1**4
        - 12 * x * p1**3 * y
        + 6 * p1**2 * y**2
    )
    c = canonical_form(ode, y)
    assert c.symmetry_class == "S^3_6"
    assert _schwarzian(c)


def test_schwarz_example_6_31():
    """Example 5.42, Theorem 6.29 b)."""
    x = Symbol("x")
    y = Function("y")(x)
    p1, p2, p3 = y.diff(x), y.diff(x, 2), y.diff(x, 3)
    ode = (
        (x / ((x - 1) * y) * p1**2 + p1) * p3
        - (3 * x / ((x - 1) * y) * p1 + Rational(3, 2)) * p2**2
        + (3 * x / ((x - 1) * y**2) * p1**3 + 3 / ((x - 1) ** 2 * y) * p1**2) * p2
        + 3 * x * (x - 2) / ((x - 1) ** 2 * y**2) * p1**4
        + 2 * (x**2 - 3 * x + 3) / ((x - 1) ** 2 * y) * p1**3
        + (x**2 - 4 * x + 6) / (2 * (x - 1) ** 2) * p1**2
    )
    c = canonical_form(ode, y)
    assert c.symmetry_class == "S^3_6"
    assert _schwarzian(c)


@pytest.mark.slow
@pytest.mark.parametrize(
    "number", [n for n, k in EXPECTED.items() if k in ("S^3_{5,1}", "S^3_{5,2}")]
)
def test_five(number):
    """v''' - (a + 1) v'' + a v' = 0 (checked in canonical_form, numerically for complex a);
    a = 0 for S^3_{5,1}."""
    c = _canonical(f"Kamke {number}")
    assert c.symmetry_class == EXPECTED[number]


def test_kamke_3_27():
    """Inhomogeneous: y_p = exp(x); v''' - v'' = 0."""
    c = _canonical("Kamke 3.27")
    assert c.equation == Derivative(v, (u, 3)) - Derivative(v, (u, 2))
