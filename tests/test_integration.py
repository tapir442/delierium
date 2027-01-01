"""Tests for delierium.integration: integration of ODEs by their symmetries
(#43), reduction of order by one generator and lie_solve (#14), parametric
solutions (#43)."""

import random

import mpmath
import pytest
from mpmath.libmp import NoConvergence
from sympy import (
    Add,
    Derivative,
    Dummy,
    Eq,
    Float,
    Function,
    Integral,
    Lambda,
    Pow,
    Rational,
    Symbol,
    atan,
    checkodesol,
    exp,
    expand,
    expand_mul,
    expand_power_base,
    factor,
    lambdify,
    log,
    mathieuc,
    mathieucprime,
    mathieus,
    mathieusprime,
    nsolve,
    powdenest,
    powsimp,
    simplify,
    solve,
    symbols,
)
from sympy.core.evalf import PrecisionExhausted
from sympy.core.function import AppliedUndef

from delierium import OrderReduction, ParametricSolution, integrate_ode, lie_solve, reduce_order
from delierium.ode_classes import SPECIAL, curve_satisfies

x, y_ = symbols("x y")
y = Function("y")(x)


def _with_limits(e):
    """e with each indefinite Integral(f(r), r) as Integral(f(s), (s, r)):
    a function of r, also where r is the variable of an outer integral
    (PZ 2.8.4.11: C1 - a Integral(sinh(r lam)**m, r) inside an integral in r)."""
    return e.replace(
        lambda i: isinstance(i, Integral) and len(i.limits) == 1 and len(i.limits[0]) == 1,
        lambda i: Integral(i.function.subs(i.variables[0], s := Dummy()), (s, i.variables[0])),
    )


def _outer(integral):
    """A repeated Integral(f, ..., (r, u)) as r, u and the integrand in r:
    Integral(f, ...), or f (PZ 3.1.3.18: Integral(g, (s, r), (r, x)));
    None unless the last limit is (r, u)."""
    if len(integral.limits[-1]) != 2:
        return None
    r, u = integral.limits[-1]
    inner = integral.limits[:-1]
    return r, u, Integral(integral.function, *inner) if inner else integral.function


# the variable of integration in the keys of antiderivatives
_VARIABLE = Dummy("r")


class _Antiderivative(Function):
    """J(u) with J' = f for an Integral(f(r), (r, u)), u any expression."""

    integrand = None

    def fdiff(self, argindex=1):
        return self.integrand(self.args[0])


def _antiderivative(f, r, replaced, classes):
    """The function J(u) with J'(u) = f(u), the antiderivatives in f
    replaced too; one per integrand in classes."""
    key = powsimp(f.xreplace({r: _VARIABLE}))
    if key not in classes:
        classes[key] = type(
            f"K{len(classes)}",
            (_Antiderivative,),
            {"integrand": staticmethod(lambda u: replaced(f.subs(r, u)))},
        )
    return classes[key]


def _antiderivatives(expressions, t=x):
    """The expressions with each antiderivative Integral(f, (r, u)), u = t
    or u one of the symbols t (x and Y = y(x)), replaced by a function
    J_k(u), and the rules J_k'(u) -> f(u); in f too (nested integrals).
    An integrand free of t at a limit u in t, Integral(f, (r, Y/x)) (PZ
    2.9.2.33), becomes a function K(u) whose derivative is f(u)."""
    ts = t if isinstance(t, tuple) else (t,)
    functions, replacement, rules, classes = {}, {}, {}, {}

    def other(e):
        for integral in sorted(e.atoms(Integral), key=str):
            if (outer := _outer(integral)) is None:
                continue
            r, u, f = outer
            if u in ts or not u.has(*ts) or f.has(*ts):
                continue
            factor, f = f.as_independent(r, as_Add=False)
            replacement[integral] = factor * _antiderivative(f, r, replaced, classes)(u)
        return e.xreplace(replacement)

    def replaced(e):
        e = other(e)
        for integral in sorted(e.atoms(Integral), key=str):
            if (outer := _outer(integral)) is None or outer[1] not in ts:
                continue
            r, u, f = outer
            # constant factors out: Integral(a f) and a Integral(f) are one J
            factor, f = f.as_independent(r, as_Add=False)
            # one J for one integrand: any variable r, r**n/r = r**(n - 1) (PZ 1.2.8.7)
            key = (powsimp(f.xreplace({r: _VARIABLE})), u)
            if key not in functions:
                functions[key] = J = Function(f"J{len(functions)}")(u)
                rules[J.diff(u)] = replaced(f.subs(r, u))
            replacement[integral] = factor * functions[key]
        return e.xreplace(replacement)

    return [replaced(_with_limits(e)) for e in expressions], rules


def _argument(v):
    """An argument of an arbitrary function in one form, for positive values:
    sqrt(1 - y**2/(x**2 + y**2)) is x/sqrt(x**2 + y**2) (PZ 1.7.1.24)."""
    v = powdenest(v, force=True)
    roots = [p for p in v.atoms(Pow) if p.base.is_Add and p.exp.is_Rational and p.exp.q > 1]
    v = v.xreplace({p: expand_power_base(factor(p.base) ** p.exp, force=True) for p in roots})
    v = powdenest(v, force=True)
    return expand(v, force=True)


def _as_symbols(expressions, rules):
    """The expressions with the functions J_k(x) of the rules and the
    arbitrary functions f(x), f'(x), ... as free symbols: independent values at
    a point."""
    values = {J.args[0]: Dummy(J.args[0].name) for J in rules}
    expressions = [e.xreplace(values) for e in expressions]
    found = sorted(set().union(*(e.atoms(_Antiderivative) for e in expressions)), key=str)
    # the same symbol in every expression (PZ 2.1.4.46)
    values = {K: Dummy(str(K.func)) for K in found}
    expressions = [e.xreplace(values) for e in expressions]
    # one value for f(a (x + b Y/a) + c) and f(a x + b Y + c) (PZ 1.7.1.1),
    # f(log(x exp(Y))) and f(log(x) + Y) (1.7.5.15; positive values)
    expressions = [
        e.replace(
            lambda a: isinstance(a, AppliedUndef),
            lambda a: a.func(*(_argument(v) for v in a.args)),
        )
        for e in expressions
    ]
    # Mathieu functions (no numeric values in mpmath): their derivatives use only
    # Mathieu's equation, so values and first derivatives are free (PZ 3.1.6.1)
    mathieu = (mathieuc, mathieus, mathieucprime, mathieusprime)
    expressions = [
        e.replace(
            lambda a: isinstance(a, mathieu),
            lambda a: a.func(*(expand(v, force=True) for v in a.args)),
        )
        for e in expressions
    ]
    for kind in (*mathieu, Derivative, AppliedUndef):
        found = sorted(set().union(*(e.atoms(kind) for e in expressions)), key=str)
        arbitrary = {a: Dummy(str(a)) for a in found}
        expressions = [e.xreplace(arbitrary) for e in expressions]
    return expressions


def _curve_points(variables, rng):
    """40 random points, all positive, then 40 with constants of both signs:
    x > 0 in log(x) may need a negative one (PZ 3.4.4.10), then 920 with every
    symbol of both signs (2.3.1.14: real only there; 2.5.2.38: true at 1 of 20).
    No fractions of small numbers: three of 200 points had p = 37/37, a zero of a wrong curve."""
    for k in range(1000):
        yield [
            mpmath.mpf(rng.uniform(11, 97))
            / 37
            * (rng.choice((1, -1)) if k >= 80 or (k >= 40 and s.name[0] == "C") else 1)
            for s in variables
        ]


def _parametric_residual(ode, curve, order, points):
    """residual for a ParametricSolution: y', y'', ... as quotients of
    derivatives by the parameter p; antiderivatives in p as in residual."""
    p, q = curve.parameter, curve.second
    if curve.relation is None:
        (X, Y), rules = _antiderivatives([curve.x, curve.y], p)

        def dp(e):
            return e.diff(p).subs(rules)

    else:
        # both parameters are free, the relation gives the constant and dq/dp
        relation = curve.relation.lhs - curve.relation.rhs
        (X, Y, R), rules = _antiderivatives([curve.x, curve.y, relation], (p, q))
        slope = -R.diff(p).subs(rules) / R.diff(q).subs(rules)
        assert constants(curve.relation) and not constants(Eq(slope, 0))

        def dp(e):
            return e.diff(p).subs(rules) + e.diff(q).subs(rules) * slope

    derivatives = [Y]
    for _ in range(order):
        derivatives.append(dp(derivatives[-1]) / dp(X))
    terms = []
    for e in Add.make_args(expand_mul(ode)):
        for k in range(order, 0, -1):
            e = e.subs(Derivative(y, (x, k)), derivatives[k])
        terms.append(e.subs(y, Y).subs(x, X))
    terms = _as_symbols(terms, rules)
    # the principal branches of fractional powers hold on part of the curve
    # (Emden-Fowler, #218, y = s**2 in sqrt(y) = s): enough points where it
    # vanishes, a wrong curve vanishes nowhere. Compared with the largest term:
    # where all are tiny, every curve would pass (2.5.2.72)
    variables = sorted(set().union(*(e.free_symbols for e in terms)), key=str)
    return _vanishes(variables, terms, points)


def _vanishes(variables, terms, points):
    """Whether the sum of the terms is zero, relative to the largest one, at
    enough points."""
    # lambdify: evalf on the large curves of several Bäcklund steps is slow
    f = lambdify(variables, terms, modules=[SPECIAL, "mpmath"], cse=True)
    checked = 0
    for point in _curve_points(variables, random.Random(0)):
        try:
            with mpmath.workdps(50):
                values = [mpmath.mpmathify(v) for v in f(*point)]
                size = max(abs(v) for v in values) if len(values) > 1 else 1
                value = abs(mpmath.fsum(values)) / size
        except (
            ValueError,
            ZeroDivisionError,
            TypeError,
            OverflowError,
            mpmath.libmp.NoConvergence,
        ):
            continue
        if value < 1e-15:
            checked += 1
            if checked == points:
                return True
    return False


def residual(ode, relation, order, points=3):
    """The ODE holds on the family of curves relation = 0 at random points:
    y', y'', ... by implicit differentiation, a constant solved for. An
    antiderivative Integral(f, (r, x)) is a function J(x) with J' = f in the
    derivatives, then a free symbol like the constant (#218). A
    ParametricSolution by derivatives in its parameter."""
    arguments = [a for f in ode.atoms(AppliedUndef) if f != y for a in f.args]
    concrete = any(
        isinstance(d, Derivative) and d.expr == y for a in arguments for d in a.atoms(Derivative)
    ) or (
        # f(x**2 + y**2) on x = r cos(phi), y = r sin(phi)
        order == 1 and bool(arguments) and isinstance(relation, ParametricSolution)
    )
    if concrete:
        ode, relation = _with_functions(ode, relation)
    if isinstance(relation, ParametricSolution):
        return _parametric_residual(ode, relation, order, points)
    if concrete:
        return _concrete_residual(ode, relation, order, points)
    return _relation_residual(ode, relation, order, points)


def _with_functions(ode, relation):
    """The ODE and the solution with p + q1 atan(r1 u1) - ... for each arbitrary
    function f(u1, ...), p, q, r random (small,
    sqrt(1 - f**2) is real in PZ 1.8.1.6, and bounded: exp(exp(z)) in nsolve
    takes all memory): f(y') with y' = dy/dp by the
    parameter is not recognized as f(p) (PZ 1.8.1.11)."""
    rng = random.Random(2)
    numbers = {}

    def value(f):
        if (f.func, len(f.args)) not in numbers:
            numbers[f.func, len(f.args)] = [
                Rational(rng.randint(20, 90), 300) for _ in range(2 * len(f.args) + 1)
            ]
        c = numbers[f.func, len(f.args)]
        terms = zip(c[1::2], c[2::2], f.args, strict=True)
        # both signs: F(C1, u) = 0 has a solution
        return c[0] + sum((-q if k else q) * atan(r * u) for k, (q, r, u) in enumerate(terms))

    def arbitrary(e):
        return isinstance(e, AppliedUndef) and e != y

    def concrete(e):
        found = [d for d in e.atoms(Derivative) if arbitrary(d.expr)]
        e = e.xreplace({d: d.replace(arbitrary, value).doit() for d in found})
        return e.replace(arbitrary, value)

    ode = concrete(ode)
    if isinstance(relation, ParametricSolution):
        curve = (concrete(relation.x), concrete(relation.y))
        connection = relation.relation
        if connection is not None:
            connection = Eq(concrete(connection.lhs - connection.rhs), 0, evaluate=False)
        return ode, ParametricSolution(relation.parameter, *curve, relation.second, connection)
    return ode, Eq(concrete(relation.lhs - relation.rhs), 0, evaluate=False)


def _concrete_residual(ode, relation, order, points):
    """residual for a relation without arbitrary
    functions: y (or x) solved for numerically, at enough points (the roots
    hold on one branch, a wrong relation vanishes nowhere)."""
    Y = Dummy("Y")
    F = relation.lhs.subs(y, Y)
    e = ode
    for k, d in reversed(list(enumerate(_implicit_derivatives(F, Y, {}, order)))):
        e = e.subs(Derivative(y, (x, k)) if k else y, d)
    variables = sorted(e.free_symbols | F.free_symbols, key=str)
    # y(x) = ... may be complex
    explicit = None if F.diff(Y).has(Y) else Y - F / F.diff(Y)
    rng = random.Random(0)
    checked = 0
    for k in range(60):
        unknown = Y if explicit is not None else (Y, x)[k % 2]
        # floats: roots of fractions like (82/37)**(37/25) are slow (PZ 1.8.1.71)
        point = {v: Float(rng.randint(11, 97), 30) / 37 for v in variables if v != unknown}
        try:
            if explicit is not None:
                root = explicit.xreplace(point).evalf(30)
            else:
                root = nsolve(F.xreplace(point), unknown, rng.choice([0.5, 1, 2]), prec=30)
            value = complex(e.xreplace({**point, unknown: root}).evalf(30))
        except (ValueError, ZeroDivisionError, TypeError, OverflowError):
            continue
        checked += abs(value) < 1e-8
        if checked == points:
            return True
    return False


def _implicit_derivatives(F, Y, rules, order):
    """Y, y', ..., y^(order) on F(x, Y) = 0 by implicit differentiation,
    the antiderivatives' rules in both variables."""

    def d(e, v):
        return e.diff(v).subs(rules)

    first = -d(F, x) / d(F, Y)
    derivatives = [Y, first]
    for _ in range(2, order + 1):
        derivatives.append(d(derivatives[-1], x) + d(derivatives[-1], Y) * first)
    return derivatives


def _value(e):
    """e at 30 digits; where that is not small, again with all the precision
    needed (strict): values like exp(exp(8)) cancel (PZ 1.2.3.12), and an
    exact zero then cannot be distinguished from 0 (counted as 0)."""
    value = complex(e.evalf(30))
    if abs(value) < 1e-8:
        return value
    try:
        return complex(e.evalf(30, strict=True, maxn=4000))
    except PrecisionExhausted:
        return 0j


def _constant(e, F):
    """The constant to eliminate from e by F = 0 and its values (none if e is free
    of it): the last one in which F is linear, by division. Only else the last one
    by solve, which simplifies and factors, with random points in SymPy's
    dmp_zz_wang: 13 s for C3 (F = p + q C3 + r/C3) in PZ 3.4.1.69, now and then
    many minutes."""
    found = sorted((s for s in F.free_symbols if s.name[0] == "C"), key=str, reverse=True)
    for c in found:
        slope = F.diff(c)
        if slope != 0 and not slope.has(c):
            return c, [-F.subs(c, 0) / slope] if e.has(c) else []
    return found[0], solve(F, found[0]) if e.has(found[0]) else []


def _relation_residual(ode, relation, order, points):
    """residual for an equation relation."""
    Y = Dummy("Y")
    F = (relation.lhs - relation.rhs).subs(y, Y)
    # integrals in y(x) too (Integral(f, (r, y(x))) from a quadrature in y)
    (F,), rules = _antiderivatives([F], (x, Y))
    derivatives = _implicit_derivatives(F, Y, rules, order)
    e = ode
    for k in range(order, 0, -1):
        e = e.subs(Derivative(y, (x, k)), derivatives[k])
    e = e.subs(y, Y)
    e, F = _as_symbols([e, F], rules)
    c, explicit = _constant(e, F)
    rng = random.Random(0)
    checked = 0
    for _ in range(20):
        point = {
            s: Rational(rng.randint(11, 97), 37)
            for s in sorted((e.free_symbols | F.free_symbols) - {c}, key=str)
        }
        try:
            # an additive constant drops out of the derivatives
            if len(explicit) == 1:
                point[c] = explicit[0].xreplace(point)
            elif e.has(c):
                point[c] = nsolve(F.xreplace(point), c, 1)
            value = _value(e.xreplace(point))
        # hypergeometric values may not converge at a point (PZ 2.1.4.22 on 3.13),
        # powers with large exponents overflow (2.1.4.31)
        except (
            ValueError,
            ZeroDivisionError,
            TypeError,
            NotImplementedError,
            NoConvergence,
            OverflowError,
        ):
            continue
        if value != value or abs(value) == float("inf"):
            continue
        if abs(value.imag) > 1e-8:
            # a power of a negative number: another branch of the root (PZ 2.9.4.2)
            continue
        assert abs(value) < 1e-8, (relation, point, value)
        checked += 1
        if checked == points:
            return True
    return False


def constants(relation):
    return {s for s in relation.free_symbols if s.name[0] == "C" and s.name[1:].isdigit()}


def test_residual_constant():
    """The constant eliminated is the last one in which the relation is linear."""
    c1, c2, c3 = symbols("C1:4")
    assert _constant(c3, c1 + x * c2 + c3 + 1 / c3) == (c2, [])
    assert _constant(c2, c1 + x * c2 + c3 + 1 / c3)[0] == c2
    assert _constant(c1, x - c1**3) == (c1, solve(x - c1**3, c1))


def test_residual_rejects():
    """y'' + y'**2/y = 0: y**2 = C1 + C2 x, not y**2 = C1 + C2 x + x**2; and
    y = C1 + C2 x + 1/C2 for y'' = 0 (C1 linear), not with x**2."""
    c1, c2 = symbols("C1:3")
    ode = y.diff(x, 2) + y.diff(x) ** 2 / y
    assert residual(ode, Eq(y**2, c1 + c2 * x), 2)
    with pytest.raises(AssertionError):
        residual(ode, Eq(y**2, c1 + c2 * x + x**2), 2)
    line = y.diff(x, 2)
    assert residual(line, Eq(y, c1 + c2 * x + 1 / c2), 2)
    with pytest.raises(AssertionError):
        residual(line, Eq(y, c1 + c2 * x + 1 / c2 + x**2), 2)


@pytest.mark.parametrize(
    "ode, generators, order",
    [
        # Hydon (5.10): translation and scaling of y
        (y.diff(x, 2) - y.diff(x) ** 2 / y, [(1, 0), (0, y_)], 2),
        # y'' = 0 by two of its eight symmetries
        (y.diff(x, 2), [(1, 0), (0, 1)], 2),
        # the harmonic oscillator: d/dx and the superposition with sin x
        (y.diff(x, 2) + y, [(1, 0), (0, y_)], 2),
        # Ermakov-Pinney: sl(2), a two-dimensional subalgebra suffices
        (y.diff(x, 2) - y**-3, [(1, 0), (2 * x, y_)], 2),
        # y''' = y''**2/y': three translations and scalings, solvable
        (y.diff(x, 3) - y.diff(x, 2) ** 2 / y.diff(x), [(1, 0), (0, 1), (x, 0)], 3),
        # a first order ODE with a scaling (homogeneous)
        (y.diff(x) - (x + y) / x, [(x, y_)], 1),
        # a Riccati equation with a scaling (Hydon, Example 2.10 type)
        (y.diff(x) - x * y**2 + 2 * y / x + 1 / x**3, [(x, -2 * y_)], 1),
    ],
)
def test_general_solution(ode, generators, order):
    solutions = integrate_ode(ode, y, x, generators)
    assert solutions
    for s in solutions:
        assert len(constants(s)) == order, s
        assert residual(ode, s, order), s


def test_orbits_are_the_solutions():
    """y' = y/x and the scaling x d/dx + y d/dy: eta = xi y', the solutions
    are its orbits, the invariant y/x is constant."""
    assert integrate_ode(y.diff(x) - y / x, y, x, [(x, y_)]) == [Eq(y, Symbol("C1") * x)]


def test_not_enough_symmetries():
    """Blasius: the translation and a scaling leave an Abel equation."""
    blasius = y.diff(x, 3) + y * y.diff(x, 2)
    with pytest.raises(NotImplementedError):
        integrate_ode(blasius, y, x, [(1, 0), (x, -y_)])


def test_default_generators():
    """Without generators: those of lie_symmetries."""
    ode = y.diff(x, 2) - y.diff(x) ** 2 / y
    for s in integrate_ode(ode, y, x):
        assert len(constants(s)) == 2
        assert residual(ode, s, 2)


def test_reduce_order():
    """y'' = y'**2/y + y'/x by y d/dy: w = y'/y, w' = w/r; the scaling of x
    commutes with y d/dy and goes down."""
    ode = y.diff(x, 2) - y.diff(x) ** 2 / y - y.diff(x) / x
    red = reduce_order(ode, (0, y_), y, x, [(x, 0)])
    assert isinstance(red, OrderReduction)
    r, w = Symbol("r"), Function("w")
    assert red.equation == Eq(Derivative(w(r), r), w(r) / r)
    assert (red.r, red.s) == (x, log(y_))
    assert red.generators == [(r, -Symbol("w"))]


def test_reduce_order_drops_others():
    """[d/dy, x**2 d/dx + x y d/dy] = x d/dy is not a multiple of d/dy: the
    generator does not go down."""
    ode = y.diff(x, 2)
    red = reduce_order(ode, (0, 1), y, x, [(x**2, x * y_)])
    assert red.generators == []


def test_reduce_order_fresh_names():
    r = Symbol("r")
    ode = y.diff(x, 2) - r * y
    red = reduce_order(ode, (0, y_), y, x)
    assert red.function.args[0] == Symbol("r1")


def test_not_an_ode():
    with pytest.raises(ValueError):
        integrate_ode(y - x, y, x, [(1, 0)])


omega = symbols("omega", positive=True)


@pytest.mark.parametrize(
    "ode, order",
    [
        # Hydon, Example 4.1: linear, S^2_8
        (y.diff(x, 2) - (3 / x - 2 * x) * y.diff(x) - 4 * y, 2),
        (y.diff(x, 2) + y.diff(x) ** 2 / y, 2),
        (y.diff(x, 2) - y.diff(x) ** 3, 2),
        # Ermakov-Pinney, S^2_{3,2}
        (y.diff(x, 2) - y**-3, 2),
        # S^2_{2,2}
        (x * y.diff(x, 2) + y.diff(x) - y.diff(x) ** 3, 2),
        # the Schwarzian derivative, S^3_6
        (y.diff(x, 3) - 3 * y.diff(x, 2) ** 2 / (2 * y.diff(x)) + 2 * omega**2 * y.diff(x), 3),
        # S^3_7
        (y.diff(x, 3), 3),
    ],
)
def test_lie_solve(ode, order):
    solutions = lie_solve(ode, y)
    assert solutions
    for s in solutions:
        assert len(constants(s)) == order, s
        assert residual(ode, s, order), s


def test_integrate_ode_by_the_class():
    """sl(3) is not solvable: integrate_ode goes to lie_solve."""
    ode = y.diff(x, 2) - y.diff(x) ** 3
    for s in integrate_ode(ode, y, x):
        assert len(constants(s)) == 2
        assert residual(ode, s, 2)


f = Function("f")


def parametric_residual(ode, curve, order):
    """The ODE on the curve x(p), y(p): y' = (dy/dp)/(dx/dp), ..."""
    p = curve.parameter
    derivatives = [curve.y]
    for _ in range(order):
        derivatives.append(derivatives[-1].diff(p) / curve.x.diff(p))
    replacement = {Derivative(y, (x, k)): derivatives[k] for k in range(1, order + 1)}
    replacement[y] = curve.y
    return simplify(ode.xreplace(replacement).xreplace({x: curve.x}).doit())


@pytest.mark.parametrize(
    "ode, generators, order",
    [
        # Kamke: y'' = f(y'), x = C1 + int dp/f(p), y = C2 + int p dp/f(p)
        (y.diff(x, 2) - f(y.diff(x)), [(1, 0), (0, 1)], 2),
        (x * y.diff(x, 2) - f(y.diff(x)), [(0, 1), (x, y_)], 2),
        (y.diff(x, 3) - f(y.diff(x, 2)), [(0, 1), (1, 0), (0, x)], 3),
        # the constants occur in and outside exponentials: absorbed in x and y together
        (
            y.diff(x, 3) - y.diff(x, 2) * f(exp(x) / y.diff(x, 2)),
            [(0, 1), (0, x), (1, y_)],
            3,
        ),
    ],
)
def test_parametric_solution(ode, generators, order):
    solutions = integrate_ode(ode, y, x, generators)
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution)
        assert len(constants(s.x + s.y)) == order, s
        assert parametric_residual(ode, s, order) == 0, s


def test_arbitrary_function_named_f():
    """y'' = f(y) + y' leaves an Abel equation in f: unsolved, not solved
    for a clashing internal function f."""
    with pytest.raises(NotImplementedError):
        integrate_ode(y.diff(x, 2) - f(y) - y.diff(x), y, x, [(1, 0)])


g, h = Function("g"), Function("h")


@pytest.mark.parametrize(
    "ode",
    [
        # Polyanin-Zaitsev 1.1.4: dsolve's 1st_exact left y on the right (#217)
        pytest.param(g(x) * y.diff(x) - f(x) * y - h(x), marks=pytest.mark.slow),
        # 1.1.6: SymEngine's Derivative(f(y/x), y/x) does not convert back (#217)
        y.diff(x) - f(y / x),
    ],
)
def test_first_order_arbitrary_functions(ode):
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for s in solutions:
        assert checkodesol(ode, s, y) == (True, 0), s


def numeric_parametric_residual(ode, curve, order):
    """parametric_residual at random points; an antiderivative evaluated at
    p becomes the integral from 1 to p (the constants absorb the shift)."""

    def definite(e):
        return e.replace(
            lambda i: isinstance(i, Integral) and len(i.limits[0]) == 2,
            lambda i: Integral(i.function, (i.limits[0][0], 1, i.limits[0][1])),
        )

    curve = ParametricSolution(curve.parameter, definite(curve.x), definite(curve.y))
    p = curve.parameter
    derivatives = [curve.y]
    for _ in range(order):
        derivatives.append(derivatives[-1].diff(p) / curve.x.diff(p))
    replacement = {Derivative(y, (x, k)): derivatives[k] for k in range(1, order + 1)}
    replacement[y] = curve.y
    e = ode.xreplace(replacement).xreplace({x: curve.x})
    rng = random.Random(1)
    values = []
    for _ in range(3):
        point = {s: Rational(rng.randint(11, 97), 37) for s in sorted(e.free_symbols, key=str)}
        values.append(abs(complex(e.xreplace(point).evalf(30))))
    return max(values)


A, m = symbols("A m")


@pytest.mark.slow
def test_recursion_in_solve():
    """Polyanin-Zaitsev 2.5.2.29: SymPy's solve recursed without end (#217)."""
    root = Rational(1, 2)
    ode = y.diff(x, 2) - A * x**-root * y**-root * y.diff(x) ** (3 * root)
    generators = [(x, 0), (0, y_)]
    solutions = integrate_ode(ode, y, x, generators)
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution)
        assert numeric_parametric_residual(ode, s, 2) < 1e-10, s


@pytest.mark.slow
def test_symbolic_exponent():
    """Polyanin-Zaitsev 2.6.1.6, y_tt = A y**m in t = log(x): solve compared
    m/2 + 1/2 < m + 1, and the canonical form had rho = 1 (#217). On the
    curves the first integral y_t**2 - 2 A y**(m + 1)/(m + 1) is constant;
    y_t = x dy/dx = (dy/dp) x/(dx/dp), free of the integral in x(p)."""
    ode = x * y.diff(x, 2) + y.diff(x) - A * y**m / x
    solutions = integrate_ode(ode, y, x, [(x, 0), (x * log(x), -2 * y_ / (m - 1))])
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution)
        p = s.parameter
        y_t = s.y.diff(p) / (s.x.diff(p) / s.x)
        first_integral = (y_t**2 - 2 * A * s.y ** (m + 1) / (m + 1)).diff(p)
        assert len(constants(s.x + s.y)) == 2, s
        for values in ({m: 3, A: 2}, {m: Rational(5, 2), A: Rational(1, 3)}):
            for value in (Rational(3, 2), Rational(13, 5)):
                point = {c: Rational(7, 10) for c in constants(s.x + s.y)} | values | {p: value}
                assert abs(complex(first_integral.xreplace(point).evalf(30))) < 1e-20


def test_no_solution_inside_an_integral():
    """Emden-Fowler y'' = A y**2/x**5 by its two symmetries: the reduced
    relation holds the derivative inside an integral's limit; solve's
    "solution" for it still held the derivative (_w0 in the result). Now
    curves, which satisfy the ODE."""
    ode = y.diff(x, 2) - A * y**2 / x**5
    solutions = integrate_ode(ode, y, x, [(x / 3, y_), (x**2, x * y_)])
    assert solutions
    for s in solutions:
        assert isinstance(s, ParametricSolution)
        assert curve_satisfies(ode, (s.parameter, s.x, s.y), x, y, 2)


def test_root_with_a_real_solution():
    """y(3) = y y' (y(2))**(3/2) (PZ 3.2.4.28): y'**2 = G(y), and u = y(2) = G'/2
    with u' = y u**(3/2) for C1 > y**2/2 (4/(-C1 - ...)**2 before: for no
    positive C1)."""
    ode = y.diff(x, 3) - y * y.diff(x) * y.diff(x, 2) ** Rational(3, 2)
    (solution,) = integrate_ode(ode, y, x)
    (integral,) = (i for i in solution.rhs.atoms(Integral) if i.limits[0][-1] == y)
    r = integral.limits[0][0]
    u = (integral.function**-2).diff(r) / 2
    c1, c2 = symbols("C1 C2")
    for value in (Rational(1, 3), Rational(6, 5)):
        point = {c1: 3, c2: 50, r: value}
        size = complex(u.subs(point).evalf())
        assert size.real > 0 and abs(size.imag) < 1e-9
        difference = complex((u.diff(r) - r * u ** Rational(3, 2)).subs(point).evalf())
        assert abs(difference) < 1e-9
