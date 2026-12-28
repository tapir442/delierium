"""Nonlinear ODEs solved by linear ones (Polyanin-Zaitsev 3.4, 3.5.4, #276).

* linear_in_power: an ODE of order n >= 3 that is linear in w = y**k.
* schwarzian_form: 2 y' y''' - 3 y''**2 = R(x, y, y'), the left side 2 y'**2
  times the Schwarzian derivative {y, x} of y, in three forms:

  - separate, R = f(x) y'**2 + g(y) y'**4: with u'' + f u/4 = 0 and w'' = g
    w/4 (w a function of y), {w1/w2, x} = {u1/u2, x}, so that w1/w2 is a
    linear fractional function of u1/u2.
  - direct, R = f(x) y'**2 + g(x) y'**(5/2)/y: u = y'**(-1/2) and v = y u
    have the Wronskian v' u - v u' = 1, v'' + f v/4 = -g/4 is linear, and
    (u/v)' = -1/v**2 gives y = v/u = 1/(C - int dx/v**2).
  - exchanged, R = f(y) y'**4 + g(y) y'**(7/2)/x: the direct form for x as a
    function of y, with -f and -g.

y' is taken as positive.
"""

# pylint: disable=not-callable  # Function("u")(x)

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from itertools import pairwise
from typing import Any, Literal

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Rational,
    S,
    Symbol,
    expand,
    simplify,
    sqrt,
)

from delierium.kernel_factors import _vanishes
from delierium.partial_solutions import PartialSolution
from delierium.reduced_curves import _concrete

# solutions of a linear ODE e = 0 for v(t), with constants C1, C2; [] if not found
type Linear = Callable[[Expr, Expr, Symbol], list[Any]]
type Quadrature = Callable[[Expr, Symbol], Expr]


def linear_in_power(
    e: Expr, jet: Sequence[Symbol], x: Symbol
) -> tuple[Expr, list[Expr], Expr] | None:
    """k, a_0, ..., a_n and b with e(x, y, ..., y^(n)) = 0 equivalent to
    a_0 w + ... + a_n w^(n) + b = 0 for w = y**k, k from the coefficients of
    y^(n) and y' y^(n-1); None if there is none, also for k = 1 and 2.

    >>> from sympy import symbols
    >>> x, y, p, q, r, m = symbols("x y p q r m")
    >>> e = y**2 * r + 3 * m * y * p * q + m * (m - 1) * p**3 - x * y ** (2 - m)
    >>> linear_in_power(e, (y, p, q, r), x)
    (m + 1, [0, 0, 0, 1], x*(-m - 1))
    """
    n = len(jet) - 1
    lead = e.diff(jet[n])
    if lead == 0 or lead.has(*jet[1:]):
        return None
    mixed = expand(e.subs(jet[n], 0)).coeff(jet[n - 1]).coeff(jet[1])
    k = simplify(1 + mixed * jet[0] / (n * lead))
    if k in (0, 1, 2) or k.has(x, *jet):
        return None
    w = [Dummy(f"w{j}", positive=True) for j in range(n + 1)]
    values = [w[0] ** (1 / k)]
    for _ in range(n):
        values.append(Add(*(values[-1].diff(a) * b for a, b in pairwise(w))))
    at_w = (e / lead).subs(dict(zip(jet, values, strict=True)), simultaneous=True)
    at_w = expand(at_w / values[n].diff(w[n]))
    # a linear equation is known by its values at w = 1
    ones = {w[0]: S.One} | dict.fromkeys(w[1:], S.Zero)
    coefficients = [simplify(at_w.diff(a).subs(ones)) for a in w]
    rest = simplify(at_w.subs(ones) - coefficients[0])
    linear = Add(*(c * a for c, a in zip(coefficients, w, strict=True)), rest)
    positive = Dummy("x", positive=True)
    if not _vanishes(_concrete([a.subs(x, positive).doit() for a in (at_w, -linear)])):
        return None
    return k, coefficients, rest


@dataclass(frozen=True)
class SchwarzianForm:
    """2 y' y''' - 3 y''**2 = R with f and g of the module's docstring."""

    kind: Literal["separate", "direct", "exchanged"]
    f: Expr
    g: Expr


def schwarzian_form(e: Expr, jet: Sequence[Symbol], x: Symbol) -> SchwarzianForm | None:
    """The form of e(x, y, y', y'', y''') = 0, None if it has none of them.

    >>> from sympy import symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> left = 2 * p * r - 3 * q**2
    >>> schwarzian_form(left - x * p**2 - y * p**4, (y, p, q, r), x)
    SchwarzianForm(kind='separate', f=x, g=y)
    >>> schwarzian_form(left / p - x * p - p ** Rational(3, 2) / y, (y, p, q, r), x)
    SchwarzianForm(kind='direct', f=x, g=1)
    >>> schwarzian_form(left - y * p, (y, p, q, r), x)
    """
    if len(jet) != 4:
        return None
    y, p, q, r = jet
    scale = e.diff(r) / (2 * p)
    if scale == 0 or scale.has(q, r):
        return None
    right = expand(2 * p * r - 3 * q**2 - expand(e / scale))
    if right.has(q, r):
        return None
    by_power: dict[Expr, Expr] = {}
    for term in Add.make_args(right):
        coefficient, power = term.as_independent(p, as_Add=False)
        base, exponent = power.as_base_exp()
        if base != p:
            return None
        by_power[exponent] = by_power.get(exponent, S.Zero) + coefficient
    five, seven = Rational(5, 2), Rational(7, 2)
    forms: list[tuple[Literal["separate", "direct", "exchanged"], Expr, Expr, Symbol, Symbol]] = [
        ("separate", S(2), S(4), y, x),
        ("direct", S(2), five, y, y),
        ("exchanged", S(4), seven, x, x),
    ]
    for kind, first, second, not_f, not_g in forms:
        if second in by_power and by_power.keys() <= {first, second}:
            f = by_power.get(first, S.Zero)
            g = by_power[second] * (1 if kind == "separate" else not_g)
            if not f.has(not_f) and not g.has(not_g):
                return SchwarzianForm(kind, f, g)
    return None


def _general(
    q: Expr, r: Expr, t: Symbol, constants: Sequence[Symbol], linear: Linear
) -> Expr | None:
    """The general solution of v'' + q v = r with the constants given, None
    if linear does not find it.

    >>> from sympy import symbols
    >>> t, a, b, C1, C2 = symbols("t a b C1 C2")
    >>> _general(S.Zero, S.Zero, t, (a, b), lambda e, v, t: [Eq(v, C1 + C2 * t)])
    a + b*t
    """
    v = Function("v")(t)
    found = linear(v.diff(t, 2) + q * v - r, v, t)
    if not found or not isinstance(found[0], Eq) or found[0].rhs.has(v):
        return None
    value = found[0].rhs
    own = value.free_symbols - q.free_symbols - r.free_symbols - {t}
    if len(own) != 2:
        return None
    ordered = sorted(own, key=lambda c: c.name)
    return value.xreplace(dict(zip(ordered, constants, strict=True)))


def schwarzian_solution(
    form: SchwarzianForm,
    y: Expr,
    x: Symbol,
    constants: Sequence[Symbol],
    linear: Linear,
    quadrature: Quadrature,
) -> Eq | None:
    """The general solution with three constants, None if a linear equation
    is not solved.

    >>> from sympy import Integral, symbols
    >>> x, t = symbols("x t")
    >>> y, C = Function("y")(x), symbols("C1:4")
    >>> C1, C2 = C[:2]
    >>> free = lambda e, v, t: [Eq(v, C1 + C2 * t)] if e == v.diff(t, 2) else []
    >>> form = SchwarzianForm("separate", S.Zero, S.Zero)
    >>> schwarzian_solution(form, y, x, C, free, lambda e, t: Integral(e, t))
    Eq(1/y(x), (C1 + x)/(C2 + C3*x))
    """
    s = Dummy("s", positive=True)
    if form.kind == "separate":
        first = _general(form.f / 4, S.Zero, x, constants[:2], linear)
        second = (
            None
            if first is None
            else _general(-form.g.subs(y, s) / 4, S.Zero, s, constants[:2], linear)
        )
        if first is None or second is None:
            return None
        ones = [{constants[0]: 1, constants[1]: 0}, {constants[0]: 0, constants[1]: 1}]
        u1, u2 = (first.subs(one) for one in ones)
        w1, w2 = (second.subs(one).subs(s, y) for one in ones)
        c1, c2, c3 = constants
        return Eq(w1 / w2, (c1 * u1 + u2) / (c2 * u1 + c3 * u2))
    exchanged = form.kind == "exchanged"
    t = s if exchanged else x
    f, g = ((-a.subs(y, s) if exchanged else a) for a in (form.f, form.g))
    v = _general(f / 4, -g / 4, t, constants[:2], linear)
    if v is None:
        return None
    if v.is_rational_function(t):
        area = quadrature(v**-2, t)
    else:
        # integrate may not end on roots, logarithms and Bessel functions
        rho = Dummy("rho", positive=True)
        area = Integral(v.subs(t, rho) ** -2, (rho, t))
    value = 1 / (constants[2] - area)
    return Eq(x, value.subs(s, y)) if exchanged else Eq(y, value)


def schwarzian_left(
    form: SchwarzianForm, y: Expr, x: Symbol, names: Sequence[str]
) -> PartialSolution:
    """The linear equations that remain: for v = y/sqrt(y') in x, for v = x
    sqrt(y') in s = y, or those of u1, u2 in x and w1, w2 in y with the
    solution in terms of them; names for v, s, u, w, C1, C2, C3.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> y, f, g = Function("y")(x), Function("f"), Function("g")
    >>> names = ["v", "s", "u", "w", "C1", "C2", "C3"]
    >>> found = schwarzian_left(SchwarzianForm("direct", f(x), g(x)), y, x, names)
    >>> print(found.equation, found.substitution, sep="\\n")
    Eq(f(x)*v(x)/4 + Derivative(v(x), (x, 2)), -g(x)/4)
    Eq(v(x), y(x)/sqrt(Derivative(y(x), x)))
    >>> found = schwarzian_left(SchwarzianForm("separate", f(x), g(y)), y, x, names)
    >>> print(found.equation, found.second, found.substitution, sep="\\n")
    Eq(f(x)*u(x)/4 + Derivative(u(x), (x, 2)), 0)
    Eq(-g(s)*w(s)/4 + Derivative(w(s), (s, 2)), 0)
    Eq(w1(y(x))/w2(y(x)), (C1*u1(x) + u2(x))/(C2*u1(x) + C3*u2(x)))
    """
    s = Symbol(names[1])
    u, w = (Function(name) for name in names[2:4])
    f, g = (a.subs(y, s) for a in (form.f, form.g))
    if form.kind == "separate":
        u1, u2 = (Function(f"{names[2]}{k}")(x) for k in (1, 2))
        w1, w2 = (Function(f"{names[3]}{k}")(y) for k in (1, 2))
        c1, c2, c3 = (Symbol(name) for name in names[4:])
        return PartialSolution(
            (),
            Eq(u(x).diff(x, 2) + f * u(x) / 4, 0),
            Eq(w1 / w2, (c1 * u1 + u2) / (c2 * u1 + c3 * u2)),
            Eq(s, y),
            Eq(w(s).diff(s, 2) - g * w(s) / 4, 0),
        )
    v = Function(names[0])
    slope = sqrt(y.diff(x))
    if form.kind == "direct":
        return PartialSolution((), Eq(v(x).diff(x, 2) + f * v(x) / 4, -g / 4), Eq(v(x), y / slope))
    return PartialSolution(
        (), Eq(v(s).diff(s, 2) - f * v(s) / 4, g / 4), Eq(v(s), x * slope), Eq(s, y)
    )
