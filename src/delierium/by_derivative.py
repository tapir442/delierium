"""Nonlinear ODEs with a linear derivative (Polyanin-Zaitsev 2.8.1, 2.9.3.5,
3.5.4.5, 6, 10, 13, #276).

E(x, y, ..., y^(n)) is of second degree in y and its derivatives, and D E + lam E =
A L with lam a function of x, A = dE/dy^(n) and L linear of order n + 1:

    E = 2 y y'' - y'**2 + f(x) y**2 + a,  D E = 2 y (y''' + f y' + f' y/2).

On the solutions of L = 0 the ODE is one relation of second degree between the n + 1
constants (E exp(int lam dx) does not depend on x). Solutions with A = 0 are not
considered.
"""

from collections.abc import Sequence
from itertools import pairwise
from math import prod

from sympy import (
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Poly,
    Pow,
    S,
    Symbol,
    besselj,
    bessely,
    cancel,
    exp,
    expand,
    factor,
    fraction,
    nan,
    oo,
    pi,
    powdenest,
    powsimp,
    simplify,
    solve,
    together,
    zoo,
)
from sympy.core.function import AppliedUndef

from delierium.by_linear import Linear


def linear_derivative(e: Expr, jet: Sequence[Symbol], x: Symbol, top: Symbol) -> Expr | None:
    """L with D e + lam e = A L, linear in the jet y, ..., y^(n) and top = y^(n + 1)
    with the coefficient 1 of top; None if there is none.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r")
    >>> f = Function("f")(x)
    >>> linear_derivative(2 * y * q - p**2 + f * y**2 + 1, (y, p, q), x, r)
    p*f(x) + r + y*Derivative(f(x), x)/2
    >>> linear_derivative(y * q - p**2 + 1, (y, p, q), x, r) is None
    True
    """
    if not e.is_polynomial(*jet) or Poly(e, *jet).total_degree() != 2:
        return None
    a = e.diff(jet[-1])
    inside = [v for v in jet if a.has(v)]
    if not inside:
        return None
    total = e.diff(x) + sum(e.diff(v) * w for v, w in pairwise((*jet, top)))
    # the remainder of the division by a, linear in inside[-1], must vanish
    root = -a.subs(inside[-1], 0) / a.diff(inside[-1])
    lam = Dummy("lam")
    remainder = fraction(together((total + lam * e).subs(inside[-1], root)))[0]
    value = S.Zero
    for c in (coefficients := Poly(remainder, *jet, top).coeffs()):
        if c.has(lam):
            value = cancel(-c.subs(lam, 0) / c.diff(lam))
            break
    if value.has(*jet) or any(simplify(c.subs(lam, value)) != 0 for c in coefficients):
        return None
    linear = cancel((total + value * e) / a)
    if not linear.is_polynomial(*jet, top) or Poly(linear, *jet, top).total_degree() > 1:
        return None
    parts = Poly(linear, *jet, top)
    constant = simplify(parts.coeff_monomial(1))
    return constant + sum(simplify(parts.coeff_monomial(v)) * v for v in (*jet, top))


def _as_symbols(value: Expr, x: Symbol) -> tuple[Expr, dict[Symbol, Expr], Expr | None] | None:
    """value with the integrals up to x and J_nu(z), Y_nu(z) as symbols, the
    derivatives of these in x, J' and Y' also as symbols, and what vanishes: the
    Wronskian J Y' - Y J' - 2/(pi z). None if there are several nu or z.

    >>> from sympy import Integral, exp, symbols
    >>> x, t = symbols("x t", positive=True)
    >>> value, rates, w = _as_symbols(x * besselj(0, 2 * x), x)
    >>> value.subs(x, 3).free_symbols == {next(iter(rates))}
    True
    >>> list(_as_symbols(Integral(exp(t**2), (t, x)), x)[1].values())
    [exp(x**2)]
    """
    found = value.atoms(besselj, bessely)
    rates: dict[Symbol, Expr] = {}
    wronskian = None
    if len({f.args for f in found}) > 1:
        return None
    if found:
        nu, z = next(iter(found)).args
        if nu.has(x):
            return None
        J, Y, J1, Y1 = (Dummy(name) for name in ("J", "Y", "J1", "Y1"))
        dz = z.diff(x)
        rates = {J: dz * J1, Y: dz * Y1}
        for f, d in ((J, J1), (Y, Y1)):
            rates[d] = dz * (-d / z - (1 - nu**2 / z**2) * f)
        value = value.xreplace({besselj(nu, z): J, bessely(nu, z): Y})
        wronskian = J * Y1 - Y * J1 - 2 / (pi * z)
    # an integral inside another one becomes one up to x with its derivative
    known: dict[Expr, Symbol] = {}
    while integrals := {i for i in value.atoms(Integral) | _integrals(rates) if i.has(x)}:
        integral = max(integrals, key=lambda i: i.count_ops())
        if len(integral.limits) != 1 or integral.limits[0][-1] != x:
            return None
        inside = integral.function.xreplace({integral.limits[0][0]: x})
        if inside not in known:
            known[inside] = Dummy("I")
            rates[known[inside]] = inside
        value = value.xreplace({integral: known[inside]})
        rates = {v: d.xreplace({integral: known[inside]}) for v, d in rates.items()}
    return value, rates, wronskian


def _integrals(rates: dict[Symbol, Expr]) -> set[Expr]:
    """The integrals in the derivatives.

    >>> from sympy import symbols
    >>> x, a, b = symbols("x a b")
    >>> _integrals({a: x * Integral(b, (b, x))})
    {Integral(b, (b, x))}
    """
    return {i for d in rates.values() for i in d.atoms(Integral)}


def _free_of(value: Expr, x: Symbol) -> Expr | None:
    """value, constant in x, written without x; None if simplify does not find it.

    >>> from sympy import symbols
    >>> x, n = symbols("x n", positive=True)
    >>> _free_of(x**n * x ** (2 - n) / x**2 + 1, x)
    2
    """
    for step in (expand, lambda v: powsimp(powdenest(expand(v), force=True)), simplify):
        value = step(value)
        if not value.has(x):
            return value
    return None


def relation(
    e: Expr, jet: Sequence[Symbol], x: Symbol, general: Expr, constants: Sequence[Symbol]
) -> Expr | None:
    """The polynomial in the constants that vanishes where general, the general
    solution of linear_derivative(e, ...) = 0, solves e = 0; None if it is not found
    without x.

    >>> from sympy import symbols
    >>> x, y, p, q, a, b, c = symbols("x y p q a b c")
    >>> relation(2 * y * q - p**2 + 1, (y, p, q), x, a + b * x + c * x**2, (a, b, c))
    4*a*c - b**2 + 1
    """
    t = Dummy("t", positive=True)
    # simplify joins roots and powers for real parameters
    real = {v: Dummy(v.name, real=True) for v in e.free_symbols - {x, *jet}}
    back = {t: x} | {r: v for v, r in real.items()}
    inside = _as_symbols(general.xreplace({x: t} | real), t)
    if inside is None:
        return None
    value, rates, wronskian = inside
    values = [value]
    for _ in jet[1:]:
        last = values[-1]
        values.append(last.diff(t) + sum(last.diff(f) * d for f, d in rates.items()))
    e = e.xreplace({x: t} | real)
    # the relation does not depend on x: at x = 0 where all is regular there
    start = [v.subs(t, 0) for v in values]
    at_zero = e.subs(t, 0).subs(dict(zip(jet, start, strict=True)))
    if (
        not rates
        and not at_zero.has(nan, zoo, oo, AppliedUndef)
        and not any(p.base == 0 for v in (at_zero, *start) for p in v.atoms(Pow))
    ):
        values, e = start, e.subs(t, 0)
    e = e.subs(dict(zip(jet, values, strict=True)))
    result = S.Zero
    for monomial, c in Poly(expand(e), *constants).terms():
        if wronskian is not None:
            Y1 = list(rates)[3]
            c = cancel(together(c.subs(Y1, solve(wronskian, Y1)[0])))
        c = _free_of(c, t)
        if c is None or c.has(*rates):
            return None
        result += c * prod(v**k for v, k in zip(constants, monomial, strict=True))
    return result.xreplace(back)


def without_one(general: Expr, condition: Expr, constants: Sequence[Symbol]) -> Expr | None:
    """general with one constant less, by the condition, linear in this constant,
    with as few constants in its coefficient as possible, the others named in
    order; None if it is not linear in any.

    >>> from sympy import symbols
    >>> x, a, b, c = symbols("x a b c")
    >>> without_one(a + b * x + c * x**2, 4 * a * c - b**2 + 1, (a, b, c))
    a + b*x + x**2*(b - 1)*(b + 1)/(4*a)
    """
    slopes = {v: condition.diff(v) for v in constants}
    linear = [v for v in constants if slopes[v] != 0 and not slopes[v].has(v)]
    if not linear:
        return None
    # the last one: usually that of the highest power
    v = min(reversed(linear), key=lambda v: len(slopes[v].free_symbols & set(constants)))
    value = general.subs(v, factor(-condition.subs(v, 0) / slopes[v]))
    others = [w for w in constants if w != v]
    return value.xreplace(dict(zip(others, constants[:-1], strict=True)))


def _promising(equation: Expr, y: Expr, order: int) -> bool:
    """False where the search for solutions does not end or takes long in vain:
    arbitrary functions in order 4 (PZ 3.5.4.10, 13), symbolic powers of
    functions, tanh(x)**m (PZ 2.8.4.46).

    >>> from sympy import Function, symbols, tanh
    >>> x, m = symbols("x m")
    >>> f, y = Function("f")(x), Function("y")(x)
    >>> equations = (y.diff(x, 3) - c * y for c in (f, x**m, tanh(x) ** m))
    >>> [_promising(e, y, 3) for e in equations], _promising(y.diff(x, 4) - f * y, y, 4)
    ([True, True, False], False)
    """
    if order > 3 and any(f != y for f in equation.atoms(AppliedUndef)):
        return False
    return not any(
        isinstance(p.base, Function) and p.exp.free_symbols
        for p in equation.atoms(Pow)
        if not isinstance(p, exp)
    )


def derivative_solution(
    e: Expr,
    jet: Sequence[Symbol],
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    linear: Linear,
) -> tuple[Expr, Expr | None] | None:
    """The linear ODE L = 0 in y(x) of linear_derivative and the general solution of e
    = 0 with the first constants, None if not found; None without such an L.
    constants: one for each derivative in L.

    >>> from sympy import Eq, Function, symbols
    >>> x, w, p, q, r, C1, C2, C3 = symbols("x w p q r C1:4")
    >>> y = Function("y")(x)
    >>> known = lambda e, y, x: [Eq(y, C1 + C2 * x + C3 * x**2)]
    >>> derivative_solution(2 * w * q - p**2 + 4, (w, p, q), x, y, (C1, C2, C3), known)
    (Derivative(y(x), (x, 3)), C1 + C2*x + x**2*(C2 - 2)*(C2 + 2)/(4*C1))
    """
    top = Dummy("top")
    if (found := linear_derivative(e, jet, x, top)) is None:
        return None
    n = len(jet)
    equation = found.subs({v: y.diff(x, k) for k, v in enumerate((*jet, top))})
    solutions = linear(equation, y, x) if _promising(equation, y, n) else []
    if not solutions or not isinstance(solutions[0], Eq) or solutions[0].rhs.has(y):
        return equation, None
    value = solutions[0].rhs
    own = sorted(value.free_symbols - equation.free_symbols - {x}, key=lambda c: c.name)
    if len(own) != n:
        return equation, None
    # u1, ..., without constant factors
    parts = [value.diff(c).as_independent(x)[1] for c in own]
    general = value.subs(dict.fromkeys(own, 0)) + sum(
        c * u for c, u in zip(constants, parts, strict=True)
    )
    condition = relation(e, jet, x, general, constants)
    if condition is None:
        return equation, None
    return equation, without_one(general, condition, constants)
