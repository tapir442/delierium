"""Tests for delierium.solve: generators by an ansatz (#9)"""

import pytest
from sympy import Function, cos, diff, exp, sin, sqrt, symbols

from delierium import lie_symmetries
from delierium.solve import (
    SolverState,
    ansatz_generators,
    candidate_functions,
    linearly_independent,
    solve_euler_ode,
)


def complete_and_verified(equation, dependent, independent):
    s = lie_symmetries(equation, dependent, independent)
    generators = s.generators()
    return s.complete(generators) and all(s.verify(generators)), generators


def test_ansatz_keeps_assumptions():
    """SymEngine has no assumptions: positive symbols must come back as they are."""
    x, a = symbols("x a", positive=True)
    y = symbols("y")
    X, Y = Function("X")(x, y), Function("Y")(x, y)
    system = [diff(X, x) - a * X, diff(X, y), diff(Y, y)]
    found = ansatz_generators(system, [X, Y], [x, y], 1, [exp(a * x)])
    assert (exp(a * x), 0) in found
    assert set().union(*(c.free_symbols for g in found for c in g)) <= {x, y, a}


def test_sl3_needs_log():
    """y'' = y'**2/y, linearized by w = log y: sl(3), with y log(y)**2."""
    x = symbols("x")
    y = Function("y")(x)
    ok, generators = complete_and_verified(diff(y, x, 2) - diff(y, x) ** 2 / y, y, x)
    assert ok and len(generators) == 8


def test_baumann_4_3_3():
    """u'' + u'/x - e^u = 0: Baumann's two generators, with log x."""
    x = symbols("x")
    u = Function("u")(x)
    ok, generators = complete_and_verified(diff(u, x, 2) + diff(u, x) / x - exp(u), u, x)
    assert ok and len(generators) == 2


def test_kamke_7_16():
    x = symbols("x")
    y = Function("y")(x)
    eq = 3 * diff(y, x, 2) * diff(y, x, 4) - 5 * diff(y, x, 3) ** 2
    ok, generators = complete_and_verified(eq, y, x)
    assert ok and len(generators) == 6


def test_tang_rotation():
    """u_t = u_xx/(1 + u_x**2): five, among them the rotation (-u, 0, x)."""
    x, t, u_ = symbols("x t u")
    u = Function("u")(x, t)
    ok, generators = complete_and_verified(
        diff(u, t) - diff(u, x, 2) / (1 + diff(u, x) ** 2), u, [x, t]
    )
    assert ok and (-u_, 0, x) in generators


@pytest.mark.slow
def test_cylindrical_kdv_needs_sqrt():
    """u_t + 6 u u_x + u_xxx + u/(2t) = 0: generators with sqrt(t), 1/sqrt(t)."""
    x, t = symbols("x t")
    u = Function("u")(x, t)
    eq = diff(u, t) + 6 * u * diff(u, x) + diff(u, x, 3) + u / (2 * t)
    ok, generators = complete_and_verified(eq, u, [x, t])
    assert ok and any(g[0] == 12 * sqrt(t) for g in generators)


def test_infinite_algebra_gives_a_part():
    """The heat equation: the six point symmetries and polynomial solutions."""
    x, t = symbols("x t")
    u = Function("u")(x, t)
    s = lie_symmetries(diff(u, t) - diff(u, x, 2), u, [x, t])
    generators = s.generators(max_degree=2, functions=[])
    assert not s.complete(generators)
    assert all(s.verify(generators)) and len(generators) >= 6


@pytest.mark.slow
def test_infinite_algebra_without_function_search():
    """The vacuum Maxwell equations (dimension oo): no families of functions
    the system does not point to; generators() returned after 30 min (#227)."""
    X = symbols("t x y z")
    t, x, y, z = X
    E1, E2, E3, B1, B2, B3 = fields = [
        Function(n)(*X) for n in ("E1", "E2", "E3", "B1", "B2", "B3")
    ]
    equations = [
        diff(B1, t) + diff(E3, y) - diff(E2, z),
        diff(B2, t) + diff(E1, z) - diff(E3, x),
        diff(B3, t) + diff(E2, x) - diff(E1, y),
        diff(E1, t) - diff(B3, y) + diff(B2, z),
        diff(E2, t) - diff(B1, z) + diff(B3, x),
        diff(E3, t) - diff(B2, x) + diff(B1, y),
    ]
    s = lie_symmetries(equations, fields, list(X))
    generators = s.generators(max_degree=1)
    assert len(generators) == 34 and all(s.verify(generators))


def test_linearly_independent_across_components():
    """One random combination of the components per point (#227): (1, 1) is
    the sum of the two before it, (x, 1) is not."""
    x = symbols("x")
    generators = [(1, 0), (0, 1), (1, 1), (x, 1), (2 * x, 2)]
    assert linearly_independent(generators, [x]) == [(1, 0), (0, 1), (x, 1)]


def test_ansatz_generators_linear_system():
    x, y = symbols("x y")
    X, Y = Function("X")(x, y), Function("Y")(x, y)
    system = [diff(X, y), diff(Y, y), diff(X, x)]
    assert ansatz_generators(system, [X, Y], [x, y], 1) == [(1, 0), (0, 1), (0, x)]


def test_candidate_functions():
    t = symbols("t")
    assert [sqrt(t), 1 / t] in candidate_functions([t])


def test_candidate_functions_order():
    """1/t in the equation (cleared from the determining equations: powers of
    t in some terms only) puts the families of t first (#9)."""
    x, t = symbols("x t")
    u = Function("u")(x, t)
    s = lie_symmetries(diff(u, t) + 6 * u * diff(u, x) + diff(u, x, 3) + u / (2 * t), u, [x, t])
    families = candidate_functions(s.coordinates, s.determining_equations)
    assert [sqrt(t), 1 / t] in families[:3]
    assert families.index([sqrt(t), 1 / t]) < families.index([sqrt(x), 1 / x])


def test_linear_ode_solved_by_dsolve():
    """y''' = 7y' - 6y (Hydon, Exercise 3.5): the reduction leaves an ODE for
    the y-independent part of Y, solved by dsolve: exp(x), exp(2x),
    exp(-3x) (the infinitesimals must not be multiplied by a denominator)."""
    x = symbols("x")
    y = Function("y")(x)
    ok, generators = complete_and_verified(diff(y, x, 3) - 7 * diff(y, x) + 6 * y, y, x)
    assert ok and (0, exp(-3 * x)) in generators


def test_constant_coefficient_is_not_one_term():
    """c * g' = 0 with an unknown constant c does not give g' = 0."""
    from delierium.solve import _one_term  # pylint: disable=import-outside-toplevel

    x, c = symbols("x c")
    g = Function("g")(x)
    assert _one_term(c * diff(g, x), [g], [c]) is None
    assert _one_term(x * diff(g, x), [g], [c]) == (g, {x: 1})


def test_steps_without_ansatz():
    """Blasius is solved by integration and dsolve alone: the generators
    come from the remaining constants."""
    from delierium.solve import (  # pylint: disable=import-outside-toplevel
        integrate_one_term,
        solve_linear_ode,
    )

    x = symbols("x")
    y = Function("y")(x)
    s = lie_symmetries(diff(y, x, 3) + y * diff(y, x, 2), y, x)
    generators = s.generators(steps=[integrate_one_term, solve_linear_ode])
    assert s.complete(generators) and all(s.verify(generators))


def test_own_step():
    """A step of one's own, before the default ones: called, and its
    substitution kept (here X = F(x), as integrate_one_term would)."""
    from delierium.solve import default_steps  # pylint: disable=import-outside-toplevel

    x, y_ = symbols("x y")
    y = Function("y")(x)
    calls = []

    def x_independent_of_y(state):
        calls.append(len(state.system))
        X = next((f for f in state.functions if f.func.__name__ == "X"), None)
        if X is None or y_ not in X.args:
            return False
        new = state.fresh_function([x])
        state.log(f"  own step: {X} = {new}")
        state.substitute(X, new, [new])
        return True

    s = lie_symmetries(diff(y, x, 3) + y * diff(y, x, 2), y, x)
    generators = s.generators(steps=[x_independent_of_y, *default_steps()])
    assert calls and s.complete(generators) and all(s.verify(generators))


def test_step_that_always_changes_stops():
    from delierium.solve import SolverState, run_steps  # pylint: disable=import-outside-toplevel

    x = symbols("x")
    X = Function("X")(x)
    state = SolverState([diff(X, x, 2)], [X], [x])
    run_steps(state, [lambda s: True], max_iterations=5)
    assert state.history[-1] == "stopped after 5 steps"


def test_root_of_coordinate_with_arbitrary_function():
    """A root of x next to an arbitrary f(x) and its derivative: x = s**2 is
    not substituted into Derivative(f(x), x) (Kamke 6.170)."""
    from delierium.solve import _identity_coefficients  # pylint: disable=import-outside-toplevel

    x, a, b = symbols("x a b")
    f = Function("f")(x)
    e = a * sqrt(x) + b * diff(f, x) + a * f
    conditions, method = _identity_coefficients(e, [x], [a, b])
    assert method == "split" and set(conditions) == {a, b}


def test_kamke_6_170_no_error():
    """x y y'' + x y'**2 + a y y' + f(x) = 0 with f arbitrary: the generators
    found satisfy the determining equations."""
    x, a = symbols("x a")
    y = Function("y")(x)
    f = Function("f")(x)
    s = lie_symmetries(x * y * diff(y, x, 2) + x * diff(y, x) ** 2 + a * y * diff(y, x) + f, y, x)
    generators = s.generators()
    assert generators and all(s.verify(generators))


def test_harmonic_oscillator_needs_sin_cos():
    """y'' + y = 0: sl(3) with sin, cos, sin(2x), ...; exactly 8 generators
    although sin(x)**2 + cos(x)**2 = 1 makes ansatz solutions dependent."""
    x = symbols("x")
    y = Function("y")(x)
    ok, generators = complete_and_verified(diff(y, x, 2) + y, y, x)
    assert ok and (0, sin(x)) in generators


def test_linearly_independent():
    x, y, a = symbols("x y a")
    generators = [(1, 0), (sin(x) ** 2, y), (cos(x) ** 2, -y), (a, 0), (0, x * y), (0, 0)]
    assert linearly_independent(generators, [x, y]) == [(1, 0), (sin(x) ** 2, y), (0, x * y)]


def test_euler_ode_with_symbolic_exponents():
    """c y'**2 + (a y + b) y'' = 0 (Kamke 6.168): Euler equations in a y + b
    with roots 1 + c/a, -c/a of the indicial polynomial; powers of a y + b
    with exponents differing by integers are not independent functions."""
    x, a, b, c = symbols("x a b c")
    y = Function("y")(x)
    ok, generators = complete_and_verified(c * diff(y, x) ** 2 + (a * y + b) * diff(y, x, 2), y, x)
    assert ok and len(generators) == 8


def test_euler_ode_with_symbolic_power_of_the_variable():
    """Polyanin-Zaitsev 2.6.3.78, y'' = -A x y'**3/y**2 + A y'**2/y: Euler
    equations with coefficients y**(A + k); factor_list could not sort them
    (TypeError: truth value of A < 3)."""
    x, A = symbols("x A")
    y = Function("y")(x)
    ode = diff(y, x, 2) + A * x * diff(y, x) ** 3 / y**2 - A * diff(y, x) ** 2 / y
    ok, generators = complete_and_verified(ode, y, x)
    assert ok and len(generators) == 8


def test_solve_euler_ode_step():
    """x**2 g'' - 2 g = 0 for g(x, y): g = F1(y)/x + x**2 F2(y)."""
    x, y = symbols("x y")
    g = Function("g")(x, y)
    state = SolverState([x**2 * diff(g, x, 2) - 2 * g], [g], [x, y])
    assert solve_euler_ode(state)
    f1, f2 = state.functions
    assert not state.system and f1.args == f2.args == (y,)
    assert state.infinitesimals == [f1 / x + x**2 * f2]


def test_exponentials_with_a_parameter():
    """a y y' + b y**2 + y y'' - y'**2 = 0 (Kamke 6.117): dsolve gives a
    Piecewise in a and, by another hint, exp(a*(C1 + x)), not linear in C1;
    the generators need exp(a x) and exp(-a x)."""
    x, y_, a, b = symbols("x y a b")
    y = Function("y")(x)
    equation = a * y * diff(y, x) + b * y**2 + y * diff(y, x, 2) - diff(y, x) ** 2
    ok, generators = complete_and_verified(equation, y, x)
    assert ok and (0, y_ * exp(-a * x)) in generators


def test_negative_powers_beyond_the_function_degree():
    """#166: (0, 1/(x**3 y)) and (0, 1/(x**4 y)) need 1/x**4: found
    beyond max_degree once the families that helped fall short."""
    x = symbols("x")
    y = Function("y")(x)
    s = lie_symmetries((x**4 * y * y.diff(x) + 2 * x**3 * y**2 + x).diff(x), y, x)
    generators = s.generators()
    assert s.complete(generators)
    assert all(s.verify(generators))


def test_commutators_complete_kamke_6_210():
    """#175: (1 - 3 y**2) y'**2 + (y**2 + 1) y y'' = 0, sl(3): the solver
    finds 7 generators, the 8th is a commutator of two of them."""
    x = symbols("x")
    y = Function("y")(x)
    equation = (1 - 3 * y**2) * diff(y, x) ** 2 + (y**2 + 1) * y * diff(y, x, 2)
    ok, generators = complete_and_verified(equation, y, x)
    assert ok and len(generators) == 8
