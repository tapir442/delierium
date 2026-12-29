"""ODEs of order n >= 3 reduced by one order, without a search for symmetries
(Polyanin-Zaitsev 3.2-3.5, 4.2, #276).

Three kinds of reductions, each for one simple group:

* linear: u(x) = q (y' - k(x) y) where the ODE depends on y through u only
  (k = 0: y does not occur; k = 1/x: f(x, x y' - y)), then
  y = h (C + int u/(q h) dx) with h = exp(int k dx).
* scaling: x -> c x, y -> c**k y or x -> x + log c, y -> c**k y (k = 0: an
  autonomous ODE) with v = y x**(-k) and u(v) = x y'/y, or v = y e**(-k x)
  and u = y'/y (u = y' for k = 0). Then log x or x is C + int dv/(v (u - k)).
* shifted: a scaling in x - x0 and w = y + g(x) in place of x and y, with
  y + g(x) or two linear functions of x and y, zero at (x0, -g), read off the
  arguments of functions and the bases of powers.

y' is taken as positive.
"""

import cmath
import random
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import combinations, permutations
from typing import Literal

from sympy import (
    Add,
    Dummy,
    Expr,
    Function,
    LeviCivita,
    Pow,
    Rational,
    S,
    Symbol,
    cancel,
    exp,
    expand,
    factor,
    fraction,
    powdenest,
    powsimp,
    simplify,
    together,
)

from delierium.helpers import numerically_zero
from delierium.kernel_factors import _at_points, _vanishes
from delierium.reduced_curves import _concrete

type Quadrature = Callable[[Expr, Symbol], Expr]
# (parameter, v or x, u) and (parameter, x, y)
type Curve = tuple[Symbol, Expr, Expr]


@dataclass(frozen=True)
class Reduction:
    """E(v, u, u', ...) = 0 of one order less: equation in new = u(v); v and u
    in x and the symbols jet of y, y'. k, q, x0 = origin and g = shift as in the
    module's docstring."""

    kind: Literal["linear", "power", "exponential", "autonomous"]
    equation: Expr
    new: Expr
    variable: Expr
    unknown: Expr
    k: Expr
    q: Expr = S.One
    origin: Expr = S.Zero
    shift: Expr = S.Zero


def _derivatives(y: Expr, n: int, rate: Callable[[Expr], Expr]) -> list[Expr]:
    """y, y', ..., y^(n) by rate = d/dx.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _derivatives(x**3, 2, lambda e: e.diff(x))
    [x**3, 3*x**2, 6*x]
    """
    found = [y]
    for _ in range(n):
        found.append(expand(rate(found[-1])))
    return found


def _inside(e: Expr) -> list[Expr]:
    """The bases of powers and the arguments of functions in e.

    >>> from sympy import symbols
    >>> x, y, n = symbols("x y n")
    >>> _inside(exp(x) + (x + y) ** n)
    [x, x + y]
    """
    inside = [w.base for w in e.atoms(Pow)] + [a for f in e.atoms(Function) for a in f.args]
    return sorted(set(inside), key=str)


def _quotients(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> list[Expr]:
    """k(x) for the terms c (y' - k y) in e, as base of a power or argument of
    a function, k = 0 first, and m/x for m = 1, 2, 3.

    >>> from sympy import symbols
    >>> x, y, p, q, a, n = symbols("x y p q a n", positive=True)
    >>> _quotients(q - (p - a * y) ** n, x, (y, p, q))
    [0, a, 1/x, 2/x, 3/x]
    """
    y, p = jet[:2]
    found = [S.Zero]
    for a in _inside(e):
        c1, c0 = a.diff(p), a.diff(y)
        if c1 != 0 and c0 != 0 and (c1.free_symbols | c0.free_symbols).isdisjoint(jet):
            found.append(simplify(-c0 / c1))
    return list(dict.fromkeys([*found, 1 / x, 2 / x, 3 / x]))


def _linear_reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The linear reductions u = q (y' - k y).

    >>> from sympy import symbols
    >>> x, y, p, q, r, n = symbols("x y p q r n", positive=True)
    >>> (found,) = _linear_reductions(r - (x * p - y) ** n, x, (y, p, q, r))
    >>> found.unknown, found.equation
    (p*x - y, -u(x)**n + Derivative(u(x), (x, 2))/x - Derivative(u(x), x)/x**2)
    """
    y, p = jet[:2]
    order = len(jet) - 1
    u = Function("u")(x)  # pylint: disable=not-callable
    for k in _quotients(e, x, jet):
        q = fraction(together(k))[1] if k != 0 else S.One

        def rate(z: Expr, slope: Expr = u / q + k * y) -> Expr:
            return z.diff(x) + z.diff(y) * slope

        values = _derivatives(y, order, rate)
        reduced = e.subs(dict(zip(jet[1:], values[1:], strict=True)), simultaneous=True).doit()
        if reduced.has(y):
            marks = {d: Dummy(f"u{j}") for j, d in enumerate([u.diff(x, m) for m in range(order)])}
            if not _vanishes(_concrete([reduced.subs(dict(reversed(marks.items()))).diff(y)])):
                continue
            reduced = reduced.subs(y, 1)
        yield Reduction("linear", expand(reduced), u, x, expand(q * (p - k * y)), k, q)


def _no_weight(e: Expr, moved: Expr, k: Symbol, variables: Sequence[Symbol]) -> bool:
    """Whether moved = A + B k, linear in k, is certainly no constant multiple
    W e of e for any k: the rows (A, B, e) at random points have rank 3. The
    parameters are the same at all points. False if there are no values.

    >>> from sympy import symbols
    >>> x, y, k, a = symbols("x y k a", positive=True)
    >>> def moved(e):
    ...     return x * e.diff(x) + k * y * e.diff(y)
    >>> [_no_weight(e, moved(e), k, [x, y]) for e in (y**2 + a * x, y**2 + a * x + 1)]
    [False, True]
    """
    rng = random.Random(5)
    parameters = sorted(e.free_symbols - set(variables), key=str)
    at = {v: Rational(rng.randint(103, 169), 100) for v in parameters}
    known, slope = moved.subs(k, 0).subs(at), moved.diff(k).subs(at)
    rows = list(_at_points([known, slope, e.subs(at)]))[:3]
    if len(rows) < 3 or not all(len(r) == 3 and all(map(cmath.isfinite, r)) for r in rows):
        return False
    products = [
        rows[0][i] * rows[1][j] * rows[2][m] * LeviCivita(i, j, m)
        for i, j, m in permutations(range(3))
    ]
    values = [complex(v) for v in products]
    return not numerically_zero(sum(values, 0j), sum(abs(v) for v in values))


def _weight(e: Expr, x: Symbol, jet: Sequence[Symbol], power: bool) -> Expr | None:
    """k such that e = 0 is invariant under x d/dx + k y d/dy (power) or
    d/dx + k y d/dy, None if there is none.

    >>> from sympy import Function, exp, symbols
    >>> x, y, p, q, r, n = symbols("x y p q r n", positive=True)
    >>> jet = (y, p, q, r)
    >>> _weight(r - Function("f")(y / x**2) / x, x, jet, True)
    2
    >>> _weight(r - exp(x) * y**n, x, jet, False), _weight(r - x * exp(y), x, jet, True)
    (-1/(n - 1), None)
    """
    k = Dummy("k")

    def moved(term: Expr) -> Expr:
        shift = x * term.diff(x) if power else term.diff(x)
        return shift + Add(
            *((k - (j if power else 0)) * w * term.diff(w) for j, w in enumerate(jet))
        )

    ones = dict.fromkeys(jet, S.One) | {x: S.One}
    terms = _concrete(list(Add.make_args(expand(e, power_base=False, power_exp=False))))
    if _no_weight(Add(*terms), Add(*map(moved, terms)), k, [x, *jet]):
        return None
    weights = []
    for term in terms:
        value = term.subs(ones)
        if value == 0 or value.has(S.NaN, S.ComplexInfinity):
            return None
        weights.append(expand(cancel(powsimp(moved(term).subs(ones) / value))))
    solved = S.Zero
    for w in weights[1:]:
        difference = expand(w - weights[0])
        if difference.coeff(k) != 0:
            solved = simplify(-difference.subs(k, 0) / difference.coeff(k))
            break
    invariant = [moved(t).subs(k, solved) - weights[0].subs(k, solved) * t for t in terms]
    return solved if _vanishes([t for t in invariant if t != 0] or [S.Zero]) else None


def _scaling_reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The reductions by a scaling group, u(v).

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> found = list(_scaling_reductions(r - y * p, x, (y, p, q, r)))
    >>> [(f.kind, f.k, f.variable, f.unknown) for f in found]
    [('autonomous', 0, y, p), ('power', -2, x**2*y, p*x/y)]
    """
    y, p = jet[:2]
    order = len(jet) - 1
    v = Dummy("v", positive=True)
    u = Function("u")(v)  # pylint: disable=not-callable
    kinds: list[tuple[Literal["power", "exponential"], bool]] = [
        ("exponential", False),
        ("power", True),
    ]
    for kind, power in kinds:
        k = _weight(e, x, jet, power)
        if k is None:
            continue
        if kind == "exponential" and k == 0:
            values = _derivatives(v, order, lambda z: u if z == v else z.diff(v) * u)
            reduced = e.subs(dict(zip(jet, values, strict=True)), simultaneous=True).doit()
            yield Reduction("autonomous", expand(reduced), u, y, p, S.Zero)
            continue
        # y^(j) = x**(k - j) P_j or e**(k x) P_j, P_0 = v; e = 0 at x = 1 or
        # x = 0 is e = 0 for all x
        values = [v]
        for j in range(order):
            P = values[-1]
            values.append(expand((k - (j if power else 0)) * P + P.diff(v) * v * (u - k)))
        point = dict(zip(jet, values, strict=True)) | {x: S.One if power else S.Zero}
        reduced = powdenest(e.subs(point, simultaneous=True), force=True).doit()
        variable = powsimp(y * (x if power else exp(x)) ** (-k))
        yield Reduction(kind, expand(reduced), u, variable, p * (x if power else 1) / y, k)


def _shifts(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[tuple[Expr, Expr]]:
    """(x0, g) for x - x0 and y + g(x) as new variables: g from y + g(x), and
    the common zero (x0, -g) of two linear functions; no y', y'', ... in them.

    >>> from sympy import symbols
    >>> x, y, p, a, n = symbols("x y p a n")
    >>> list(_shifts((2 * y + a * x**2) ** n + (y - p) ** n, x, (y, p)))
    [(0, a*x**2/2)]
    >>> list(_shifts((x + y) ** n * (x - y + 2) ** a, x, (y, p)))
    [(0, x), (0, -x - 2), (-1, -1)]
    """
    y, lines = jet[0], []
    for a in _inside(e):
        slope = a.diff(y)
        inside = a.free_symbols
        if a.is_Symbol or slope.has(x, y) or not inside & {x, y} or inside & set(jet[1:]):
            continue
        rest = expand(a.subs(y, 0))
        if slope != 0 and rest != 0:
            yield S.Zero, expand(rest / slope)
        if not rest.diff(x).has(x):
            lines.append((rest.diff(x), slope, rest.subs(x, 0)))
    for (a1, b1, c1), (a2, b2, c2) in combinations(lines, 2):
        determinant = expand(a1 * b2 - a2 * b1)
        if determinant != 0 and (c1 != 0 or c2 != 0):
            yield (
                cancel((b1 * c2 - b2 * c1) / determinant),
                -cancel((a2 * c1 - a1 * c2) / determinant),
            )


def _shifted_reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The scaling reductions in x - x0 and y + g(x).

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> (found,) = _shifted_reductions(r - Function("f")(y + x**2), x, (y, p, q, r))
    >>> found.variable, found.unknown
    (x**2 + y, p + 2*x)
    """
    for origin, g in dict.fromkeys(_shifts(e, x, jet)):
        there = {x: x + origin}
        moved = {w: w - g.diff(x, j).subs(there) for j, w in enumerate(jet)}
        shifted = e.subs(there).subs(moved, simultaneous=True).doit()
        short = {a: s for a in _inside(shifted) if (s := cancel(a)) != a}
        shifted = expand(shifted.xreplace(short))
        if g.has(x) and shifted.has(x):
            continue
        back = {x: x - origin} | {w: w + g.diff(x, j) for j, w in enumerate(jet)}
        for found in _scaling_reductions(shifted, x, jet):
            values = [v.subs(back, simultaneous=True) for v in (found.variable, found.unknown)]
            if origin != 0:
                values = [factor(v) for v in values]
            short = {a: s for a in _inside(found.equation) if (s := cancel(a)) != a}
            yield replace(
                found,
                equation=found.equation.xreplace(short),
                variable=values[0],
                unknown=values[1],
                origin=origin,
                shift=g,
            )


def reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The reductions of e(x, y, y', ..., y^(n)) = 0 by one order; x and jet
    are positive symbols.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> found = list(reductions(r - Function("f")(p), x, (y, p, q, r)))
    >>> [(f.kind, f.unknown) for f in found]
    [('linear', p), ('autonomous', p)]
    """
    yield from _linear_reductions(e, x, jet)
    yield from _scaling_reductions(e, x, jet)
    yield from _shifted_reductions(e, x, jet)


def solution_back(
    found: Reduction, curve: Curve, x: Symbol, constant: Symbol, quadrature: Quadrature
) -> Curve:
    """x and y along a solution (t, v(t), u(t)) of the reduced equation, by
    one quadrature in t.

    >>> from sympy import Integral, symbols
    >>> x, y, p, q, r, t, C = symbols("x y p q r t C", positive=True)
    >>> (linear, *_) = reductions(r - q, x, (y, p, q, r))
    >>> solution_back(linear, (t, t, exp(t)), x, C, lambda e, v: e.integrate(v))
    (t, t, C + exp(t))
    """
    if found.origin != 0 or found.shift != 0:
        plain = replace(found, origin=S.Zero, shift=S.Zero)
        t, at_x, at_y = solution_back(plain, curve, x, constant, quadrature)
        at_x += found.origin
        return t, at_x, at_y - found.shift.subs(x, at_x)
    t, at_v, at_u = curve
    speed = at_v.diff(t)
    if found.kind == "linear":
        h = powsimp(exp(quadrature(found.k, x))) if found.k != 0 else S.One
        weight = (found.q * h).subs(x, at_v)
        return t, at_v, h.subs(x, at_v) * (constant + quadrature(at_u * speed / weight, t))
    if found.kind == "autonomous":
        return t, constant + quadrature(speed / at_u, t), at_v
    time = quadrature(speed / (at_v * (at_u - found.k)), t)
    if found.kind == "power":
        at_x = constant * exp(time)
        return t, at_x, at_v * at_x**found.k
    at_x = constant + time
    return t, at_x, at_v * exp(found.k * at_x)
