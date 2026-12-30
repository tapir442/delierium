"""ODEs of order n >= 3 reduced by one order, without a search for symmetries
(Polyanin-Zaitsev 3.2-3.5, 4.2, 5.2, #276).

Six kinds of reductions, each for one simple group:

* linear: u(x) = q (y' - k(x) y) where the ODE depends on y through u only
  (k = 0: y does not occur; k = 1/x: f(x, x y' - y)), then
  y = h (C + int u/(q h) dx) with h = exp(int k dx).
* scaling: x -> c x, y -> c**k y or x -> x + log c, y -> c**k y (k = 0: an
  autonomous ODE) with v = y x**(-k) and u(v) = x y'/y, or v = y e**(-k x)
  and u = y'/y (u = y' for k = 0). Then log x or x is C + int dv/(v (u - k)).
* shifted: a scaling in x - x0 and w = y + g(x) in place of x and y, with
  y + g(x) or two linear functions of x and y, zero at (x0, -g), read off the
  arguments of functions and the bases of powers.
* projective: q d/dx + ((n - 1)/2 q' + k) y d/dy with a quadratic q(x): v = y/h with
  h = q**((n - 1)/2) exp(k s), u(v) = dv/ds, s = int dx/q.
* logarithmic: x -> c x, y -> y + k log c or x -> x + log c, y -> y + k log c,
  a scaling of w = exp(y).
* product: a scaling in x and w = y/h(x), with y/h read off the arguments of
  functions and the bases of powers.

A sum with logarithms as a factor, lam x + m log y, is taken as the logarithm
of one product, exp(lam x) y**m.

y' is taken as positive.
"""

import cmath
import random
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import combinations, combinations_with_replacement, pairwise, permutations
from typing import Literal

from sympy import (
    Add,
    Dummy,
    Expr,
    Function,
    LeviCivita,
    Mul,
    Poly,
    Pow,
    Rational,
    S,
    Symbol,
    cancel,
    exp,
    expand,
    expand_log,
    expand_mul,
    expand_power_base,
    factor,
    factor_terms,
    fraction,
    log,
    powdenest,
    powsimp,
    simplify,
    sqrt,
    tan,
    together,
)

from delierium.helpers import numerically_zero
from delierium.kernel_factors import _at_points, _vanishes
from delierium.reduced_curves import _concrete

type Quadrature = Callable[[Expr, Symbol], Expr]
# (parameter, v or x, u) and (parameter, x, y)
type Curve = tuple[Symbol, Expr, Expr]


@dataclass(frozen=True)
class Reduction:  # pylint: disable=too-many-instance-attributes
    """E(v, u, u', ...) = 0 of one order less: equation in new = u(v); v and u
    in x and the symbols jet of y, y'. k, q, h = scale, x0 = origin and g = shift
    as in the module's docstring; logarithmic: y = log(w)."""

    kind: Literal["linear", "power", "exponential", "autonomous", "projective"]
    equation: Expr
    new: Expr
    variable: Expr
    unknown: Expr
    k: Expr
    q: Expr = S.One
    origin: Expr = S.Zero
    shift: Expr = S.Zero
    scale: Expr = S.One
    logarithmic: bool = False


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
    >>> _weight(r - (x * p - y) ** n, x, jet, True)
    -3/(n - 1)
    >>> _weight(Function("F")(y / x**2, p / x, x * r), x, jet, True)
    2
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
        at = ones
        value = term.subs(at)
        if value == 0 or any(w.base == 0 for w in value.atoms(Pow)):
            # (x y' - y)**n
            at = ones | {jet[1]: S(2)}
            value = term.subs(at)
        if value == 0 or value.has(S.NaN, S.ComplexInfinity):
            return None
        weights.append(expand(cancel(powsimp(moved(term).subs(at) / value))))
    solved = S.Zero
    for w in weights[1:]:
        difference = expand(w - weights[0])
        if difference.coeff(k) != 0:
            solved = simplify(-difference.subs(k, 0) / difference.coeff(k))
            break
    if len(terms) == 1 and weights[0].coeff(k) != 0:
        # F(...) = 0: its arguments are invariant
        solved = simplify(-weights[0].subs(k, 0) / weights[0].coeff(k))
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


def _quadratics(e: Expr, x: Symbol) -> list[tuple[Expr, Expr]]:
    """Candidates (l1, l2) for q = l1 l2: a base of degree 2 in x and 1, or two
    bases of degree 1, x among them.

    >>> from sympy import symbols
    >>> x, y, a = symbols("x y a")
    >>> _quadratics(y**2 * (x**2 + a) ** 3, x)
    [(a + x**2, 1), (x, x)]
    >>> _quadratics(x * (x + a) ** 3, x)
    [(x, x), (x, a + x), (a + x, a + x)]
    """
    found: list[tuple[Expr, Expr]] = []
    lines: list[Expr] = [x]
    for b in _inside(e):
        if b == x or not b.has(x) or not b.is_polynomial(x):
            continue
        slope = expand(b.diff(x))
        if not slope.has(x):
            lines.append(b)
        elif not expand(slope.diff(x)).has(x):
            found.append((b, S.One))
    return found + list(combinations_with_replacement(lines, 2))


def _log_rate(e: Expr, x: Symbol) -> Expr:
    """e'/e for a product of powers.

    >>> from sympy import symbols
    >>> x, a, n = symbols("x a n")
    >>> _log_rate(3 * x**n * (x + a) ** 2, x)
    n/x + 2/(a + x)
    """
    powers = [w.as_base_exp() for w in Mul.make_args(e)]
    return Add(*(n * b.diff(x) / b + n.diff(x) * log(b) for b, n in powers))


def _factors_of_y(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> list[Expr]:
    """h'/h for each argument of a function or base c (y/h(x))**m in e, or a
    polynomial in y/h, from its first two terms.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> _factors_of_y(r - Function("f")(y / x**2), x, (y, p, q, r))
    [2/x]
    >>> _factors_of_y(r - sqrt(y**2 + x**3 * y + x**6), x, (y, p, q, r))
    [3/x]
    """
    y, rates = jet[0], []
    for a in _inside(e):
        if not a.has(x) or not a.has(y) or a.has(*jet[1:]) or not a.is_polynomial(y):
            continue
        terms = Poly(a, y).terms()
        if len(terms) == 1:
            rates.append(cancel(-_log_rate(a.subs(y, 1), x) / terms[0][0][0]))
        elif len(terms) > 1:
            ((m,), c), ((j,), d) = terms[:2]
            rates.append(cancel((_log_rate(factor(d), x) - _log_rate(factor(c), x)) / (m - j)))
    return list(dict.fromkeys(rates))


def _projective_weights(e: Expr, x: Symbol, jet: Sequence[Symbol], q: Expr) -> list[Expr]:
    """k for q d/dx + ((n - 1)/2 q' + k) y d/dy: from _factors_of_y, or from
    y^(n) = c(x) y**m, where q c'/c + n q' + (m - 1) ((n - 1)/2 q' + k) = 0.

    >>> from sympy import symbols
    >>> x, y, p, z, r, a, m = symbols("x y p z r a m", positive=True)
    >>> q = x**2 + a
    >>> _projective_weights(r - y**m * q ** (-m - 2), x, (y, p, z, r), q)
    [0]
    """
    y, top = jet[0], jet[-1]
    n = len(jet) - 1
    half = Rational(n - 1, 2) * q.diff(x)
    found = [q * rate - half for rate in _factors_of_y(e, x, jet)]
    slope, rest = e.diff(top), e.subs(top, 0)
    if (
        not found
        and rest != 0
        and not (rest.is_Add or slope.is_Add or (rest * slope).has(*jet[1:]))
    ):
        m = cancel(y * (_log_rate(rest, y) - _log_rate(slope, y)))
        if m != 1 and not m.has(x, y):
            rate = _log_rate(rest, x) - _log_rate(slope, x)
            found = [-(q * rate + n * q.diff(x)) / (m - 1) - half]
    weights = [factor(cancel(together(k))) for k in found]
    return [k for k in dict.fromkeys(weights) if not k.has(x)]


def _projective_reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The reductions by q d/dx + ((n - 1)/2 q' + k) y d/dy, q quadratic in x,
    for e linear in y^(n).

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> e = r - Function("f")(y / (x**2 + 1)) / y**2
    >>> (found,) = _projective_reductions(e, x, (y, p, q, r))
    >>> found.variable, found.unknown
    (y/(x**2 + 1), (p*(x**2 + 1) - 2*x*y)/(x**2 + 1))
    """
    if e.diff(jet[-1]) == 0 or e.diff(jet[-1], 2) != 0:
        return
    for lines in _quadratics(e, x):
        for k in _projective_weights(e, x, jet, lines[0] * lines[1]):
            if found := _projective(e, x, jet, lines, k):
                yield found


def _projective(
    e: Expr, x: Symbol, jet: Sequence[Symbol], lines: tuple[Expr, Expr], k: Expr
) -> Reduction | None:
    """The reduction for q = l1 l2 and k, None if x is left in it.

    >>> from sympy import S, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> e = r - (x**2 + 1) ** -4 * y**2
    >>> _projective(e, x, (y, p, q, r), (x**2 + 1, S.One), S.Zero).variable
    y/(x**2 + 1)
    >>> _projective(r - y**2, x, (y, p, q, r), (x**2 + 1, S.One), S.Zero)
    """
    (l1, l2), n = lines, len(jet) - 1
    q, half = l1 * l2, Rational(n - 1, 2)
    d = expand(l1.diff(x) * l2 - l1 * l2.diff(x))
    if k != 0 and (l2 == 1 or d == 0):
        return None
    # h = q**half exp(int k dx/q), the exponential is (l1/l2)**(k/d)
    power = cancel(k / d) if k != 0 else S.Zero
    h = l1 ** cancel(half + power) * l2 ** cancel(half - power)
    m = half * q.diff(x) + k
    v = Dummy("v", positive=True)
    u = Function("u")(v)  # pylint: disable=not-callable
    # y^(j) = h q**(-j) P_j(x, v)
    values: list[Expr] = [v]
    for j in range(n):
        P = values[-1]
        values.append(expand(((m - j * q.diff(x)) * P + q * P.diff(x) + u * P.diff(v)).doit()))
    at = {w: h * q**-j * P for j, (w, P) in enumerate(zip(jet[:-1], values[:-1], strict=True))}
    over = q**n / (h * factor(e.diff(jet[-1])))
    terms = Add.make_args(expand_mul(e.subs(jet[-1], 0)))
    reduced = values[-1] + Add(*(_collected(t * over, at, lines) for t in terms))
    if reduced.has(x):
        reduced = expand(cancel(together(reduced.doit())))
    if reduced.has(x):
        return None
    unknown = simplify((q * jet[1] - m * jet[0]) / h)
    return Reduction("projective", reduced.doit(), u, jet[0] / h, unknown, k, q, scale=h)


def _collected(e: Expr, at: dict[Expr, Expr], bases: Sequence[Expr]) -> Expr:
    """e with the values at, the powers of the bases (as positive) combined.

    >>> from sympy import symbols
    >>> x, y, v, m = symbols("x y v m")
    >>> _collected((x + 1) ** (-2 * m) * y**m, {y: v * (x + 1) ** 2}, [x + 1])
    v**m
    """
    marks = {b: b if b.is_Symbol else Dummy("b", positive=True) for b in bases if b != 1}
    e = e.xreplace(marks).subs(
        {w: value.xreplace(marks) for w, value in at.items()}, simultaneous=True
    )
    e = e.replace(
        lambda a: a.is_Pow and a.base.is_Add, lambda a: factor_terms(expand(a.base)) ** a.exp
    )
    e = e.replace(lambda a: isinstance(a, Function), lambda a: a.func(*map(_combined, a.args)))
    return _combined(e).xreplace({m: b for b, m in marks.items()})


def _combined(e: Expr) -> Expr:
    """The powers of a product with equal bases combined, their exponents cancelled.

    >>> from sympy import symbols
    >>> x, m = symbols("x m", positive=True)
    >>> _combined(x**m * (m * x ** (1 - m)) ** 2 * x ** (m - 2))
    m**2
    """
    powers: dict[Expr, Expr] = {}
    for w in Mul.make_args(
        powdenest(expand_power_base(powdenest(e, force=True), force=True), force=True)
    ):
        base, power = w.as_base_exp()
        powers[base] = powers.get(base, S.Zero) + power
    return Mul(*(b ** cancel(n) for b, n in powers.items()))


def _in_new_function(e: Expr, x: Symbol, jet: Sequence[Symbol], y: Expr) -> Expr:
    """e for y = y(x, w), in x and jet = w, w', ...

    >>> from sympy import symbols
    >>> x, w, p, q = symbols("x w p q", positive=True)
    >>> _in_new_function(x * q + 2 * p, x, (w, p, q), w / x)
    q
    """
    follows = dict(pairwise(jet))

    def rate(z: Expr) -> Expr:
        return z.diff(x) + Add(*(z.diff(w) * d for w, d in follows.items()))

    values = _derivatives(y, len(jet) - 1, rate)
    moved = e.subs(dict(zip(jet, values, strict=True)), simultaneous=True).doit()
    return expand(powsimp(expand(moved, log=False)), log=False)


def _logarithmic_reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The scaling reductions in x and w = exp(y), where y is in an exponential.

    >>> from sympy import symbols
    >>> x, y, p, q, r, n = symbols("x y p q r n", positive=True)
    >>> (found,) = _logarithmic_reductions(r - x**n * exp(y), x, (y, p, q, r))
    >>> found.variable, found.unknown
    (x**(n + 3)*exp(y), p*x)
    """
    y, p = jet[:2]
    if not any(a.has(y) for a in e.atoms(exp)):
        return
    for found in _scaling_reductions(_in_new_function(e, x, jet, log(y)), x, jet):
        if found.kind != "autonomous":
            back = {y: exp(y), p: p * exp(y)}
            variable = exp(y) * (x if found.kind == "power" else exp(x)) ** cancel(-found.k)
            unknown = found.unknown.subs(back, simultaneous=True)
            yield replace(found, variable=variable, unknown=unknown, logarithmic=True)


def _product_reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The scaling reductions in x and w = y/h(x), h a power of x.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> (found,) = _product_reductions(x * r + 3 * q - Function("f")(x * y), x, (y, p, q, r))
    >>> found.variable, found.unknown
    (x*y, p*x + y)
    """
    y, p = jet[:2]
    for rate in _factors_of_y(e, x, jet):
        m = cancel(x * rate)
        if m == 0 or m.has(x):
            continue
        h = x**m
        for found in _scaling_reductions(_in_new_function(e, x, jet, h * y), x, jet):
            if found.kind != "autonomous":
                continue
            back = {y: y / h, p: expand(p / h - m * y / (x * h))}
            values = [v.subs(back, simultaneous=True) for v in (found.variable, found.unknown)]
            yield replace(found, variable=values[0], unknown=values[1], scale=h)


def _one_logarithm(e: Expr, variables: Sequence[Symbol], name: Callable[[Expr], Expr]) -> Expr:
    """name(P) for each sum in a product of e that is log(P) with a logarithm
    of the variables; for the terms c log(P) of e with constant c together,
    and for each such logarithm alone.

    >>> from sympy import Function, symbols
    >>> x, y, a, m = symbols("x y a m", positive=True)
    >>> _one_logarithm(a * y * (a * x + m * log(y)) + x, (x, y), Function("L"))
    a*y*L(y**m*exp(a*x)) + x
    >>> _one_logarithm(x - a * log(x) - 2 * a * log(y), (x, y), Function("L"))
    -a*L(x*y**2) + x
    """

    def joined(a: Expr) -> Expr:
        if isinstance(a, log):
            return name(a.args[0]) if a.has(*variables) else a
        if a.is_Add and any(t.atoms(log) for t in a.args if t.has(*variables)):
            return name(Mul(*map(exponential, a.args)))
        return a

    def exponential(t: Expr) -> Expr:
        logs = [w for w in Mul.make_args(t) if isinstance(w, log)]
        return logs[0].args[0] ** (t / logs[0]) if logs else exp(t)

    alone = {}
    for t in Add.make_args(e):
        c, rest = t.as_independent(*variables, as_Add=False)
        if isinstance(rest, log):
            alone[t] = (c, rest.args[0])
    if len(alone) > 1:
        forms = [
            (c, Mul(*(P ** cancel(d / c) for d, P in alone.values()))) for c, _ in alone.values()
        ]
        # x*y**2, not sqrt(x)*y
        c, product = min(forms, key=lambda form: (form[1].count_ops(), str(form)))
        logarithm = c * name(product)
        e = Add(*(t for t in Add.make_args(e) if t not in alone))
    else:
        logarithm = S.Zero
    return Add(logarithm, *(Mul(*map(joined, Mul.make_args(t))) for t in Add.make_args(e)))


def _logarithms(e: Expr, name: Callable[[Expr], Expr]) -> Expr:
    """log in place of name, of a product as a sum.

    >>> from sympy import Function, symbols
    >>> v, m, L = *symbols("v m", positive=True), Function("L")
    >>> _logarithms(1 + L(v**m), L)
    m*log(v) + 1
    """
    return e.replace(name, lambda a: expand_log(log(a)))


def reductions(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Iterator[Reduction]:
    """The reductions of e(x, y, y', ..., y^(n)) = 0 by one order; x and jet
    are positive symbols.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> found = list(reductions(r - Function("f")(p), x, (y, p, q, r)))
    >>> [(f.kind, f.unknown) for f in found]
    [('linear', p), ('autonomous', p)]
    """
    name = Function(Dummy("L").name)
    one = _one_logarithm(e, [x, *jet], name)
    for form in dict.fromkeys((e, one)):
        for kind in (
            _linear_reductions,
            _scaling_reductions,
            _shifted_reductions,
            _projective_reductions,
            _logarithmic_reductions,
            _product_reductions,
        ):
            for found in kind(form, x, jet):
                yield replace(found, equation=_logarithms(found.equation, name))


def _along(q: Expr, x: Symbol, s: Expr) -> Expr:
    """x with int dx/q = s for a quadratic q(x).

    >>> from sympy import symbols
    >>> x, s = symbols("x s")
    >>> _along(x**2 + 1, x, s), _along(x**2, x, s)
    (tan(s), -1/s)
    """
    q = expand(q)
    a, b, c = q.coeff(x, 2), q.coeff(x, 1), q.coeff(x, 0)
    root = sqrt(factor(4 * a * c - b**2))
    return (root * tan(root * s / 2) - b) / (2 * a) if root != 0 else -1 / (a * s) - b / (2 * a)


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
    t, at_x, at_y = _scaled_back(found, curve, x, constant, quadrature)
    if found.logarithmic:
        return t, at_x, expand_log(log(at_y), force=True)
    at_x += found.origin
    return t, at_x, at_y * found.scale.subs(x, at_x) - found.shift.subs(x, at_x)


def _scaled_back(
    found: Reduction, curve: Curve, x: Symbol, constant: Symbol, quadrature: Quadrature
) -> Curve:
    """solution_back in the variables of the group: x - x0 and w = y + g,
    y/h or exp(y).

    >>> from sympy import symbols
    >>> x, y, p, q, r, t, C = symbols("x y p q r t C", positive=True)
    >>> (_, found) = reductions(r - y * p, x, (y, p, q, r))
    >>> _scaled_back(found, (t, t, S(1)), x, C, lambda e, v: e.integrate(v))
    (t, C*t**(1/3), t**(1/3)/C**2)
    """
    t, at_v, at_u = curve
    speed = at_v.diff(t)
    if found.kind == "linear":
        h = powsimp(exp(quadrature(found.k, x))) if found.k != 0 else S.One
        weight = (found.q * h).subs(x, at_v)
        return t, at_v, h.subs(x, at_v) * (constant + quadrature(at_u * speed / weight, t))
    if found.kind == "autonomous":
        return t, constant + quadrature(speed / at_u, t), at_v
    if found.kind == "projective":
        at_x = _along(found.q, x, constant + quadrature(speed / at_u, t))
        return t, at_x, at_v
    time = quadrature(speed / (at_v * (at_u - found.k)), t)
    if found.kind == "power":
        at_x = constant * exp(time)
        return t, at_x, at_v * at_x**found.k
    at_x = constant + time
    return t, at_x, at_v * exp(found.k * at_x)
