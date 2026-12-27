"""First-order ODEs E(x, y, y') = 0 with arbitrary functions of y'
(Polyanin-Zaitsev 1.8, #276): two functions s, t of (x, y, p), p = y', as
coordinates on the surface E = 0.

With x = X(s, t), y = Y(s, t), p = P(s, t) on E = 0, a solution is a curve
where dy = p dx, thus

    (Y_s - P X_s) ds + (Y_t - P X_t) dt = 0.

* Both coefficients would vanish for E = F(s, t) with s and t constant on
  every solution: y' eliminated from s = C1 and F(C1, t) = 0.
* The first one vanishes: t = C1, the solution is s -> (X, Y) at t = C1
  (Clairaut's equation, t = p).
* else ds/dt = K(s, t), solved where it is separable or linear in a function
  of s (function_arguments), a curve with the parameter t (Lagrange's
  equation, t = p), or with both parameters and int ds/A(s) - int B(t) dt = C1
  where that is not solved for s.

t is an argument of an arbitrary function, s another one or x, y, p. For
y'**2 + y**2 and y'**2 - y**2 two first integrals of y'' + y = 0 and y'' - y = 0
are the coordinates (_framed), for sqrt(y'**2 + 1) polar coordinates (_polar).
Where a root is taken, one branch is returned.
"""

from collections.abc import Callable, Iterator, Sequence
from typing import NamedTuple

from sympy import (
    Abs,
    Add,
    Derivative,
    Dummy,
    Eq,
    Expr,
    Integral,
    Mul,
    Pow,
    S,
    Symbol,
    atan,
    atanh,
    cancel,
    cos,
    cosh,
    exp,
    expand,
    expand_power_exp,
    fraction,
    powsimp,
    sin,
    sinh,
    sqrt,
)
from sympy.core.function import AppliedUndef
from sympy.polys.polyerrors import PolynomialError

from delierium.function_arguments import _inverse, _linear_in, _plain, _powers, _separated
from delierium.kernel_factors import _vanishes

type Jet = tuple[Symbol, Symbol, Symbol]
type Pair = tuple[Expr, Expr]


class Curve(NamedTuple):
    """x and y with the parameter, for two parameters with the relation
    between these; without a parameter the relation x = y (left and right
    side in x and w).

    >>> from sympy import symbols
    >>> t = symbols("t")
    >>> Curve(t, t, t**2).relation is None
    True
    """

    parameter: Symbol | None
    x: Expr
    y: Expr
    second: Symbol | None = None
    relation: Eq | None = None


_SINGULAR = (S.NaN, S.ComplexInfinity, S.Infinity, S.NegativeInfinity)
# unknowns tried in one step of _eliminated
_TRIES = 4
# larger expressions are not simplified
_SIMPLIFY_OPS = 400


def _arguments(E: Expr, jet: Jet) -> list[Expr]:
    """The arguments of the arbitrary functions in E that hold x, y or p, the
    simple ones first; [] if none of them holds p.

    >>> from sympy import Function, symbols
    >>> x, w, p = symbols("x w p")
    >>> f = Function("f")
    >>> _arguments(f(x * p) + f(p), (x, w, p)), _arguments(f(x) + p, (x, w, p))
    ([p, p*x], [])
    """
    found = {a for f in E.atoms(AppliedUndef) for a in f.args if a.has(*jet)}
    if not any(a.has(jet[2]) for a in found):
        return []
    return sorted(found, key=lambda a: (a.count_ops(), str(a)))


def _partners(t: Expr, jet: Jet) -> list[Expr]:
    """Functions constant on the same curves as t = x p + n y (n constant),
    where another coordinate gives no solved form (PZ 1.8.1.25).

    >>> from sympy import symbols
    >>> x, w, p = symbols("x w p", positive=True)
    >>> _partners(x * p + 2 * w, (x, w, p)), _partners(p, (x, w, p))
    ([p*x**3], [])
    """
    x, w, p = jet
    n = t.coeff(w)
    if n == 0 or n.has(*jet) or expand(t - x * p - n * w) != 0:
        return []
    return [x ** (n + 1) * p]


def _bases(E: Expr, jet: Jet) -> list[Expr]:
    """The sums with y and p that E holds as bases of powers or factors:
    (y'**2 + 2 a y)**k (PZ 1.8.1.19).

    >>> from sympy import symbols
    >>> x, w, p, k = symbols("x w p k", positive=True)
    >>> _bases((p**2 + w) ** k * x + p, (x, w, p))
    [p**2 + w]
    """
    found = {b.as_base_exp()[0] for b in E.atoms(Pow, Mul) for b in Mul.make_args(b)}
    return sorted((b for b in found if b.is_Add and b.has(jet[1]) and b.has(jet[2])), key=str)


def _pairs(arguments: Sequence[Expr], jet: Jet, bases: Sequence[Expr] = ()) -> Iterator[Pair]:
    """The coordinates (s, t) to try.

    >>> from sympy import symbols
    >>> x, w, p = symbols("x w p")
    >>> list(_pairs([p], (x, w, p)))
    [(x, p), (w, p)]
    """
    with_p = [a for a in arguments if a.has(jet[2])]
    for t in with_p:
        for s in arguments:
            if s != t:
                yield s, t
    for t in with_p:
        for s in jet:
            if s != t and s not in arguments:
                yield s, t
        for s in (*bases, *_partners(t, jet)):
            if s not in arguments:
                yield s, t


def _root(e: Expr, v: Symbol) -> Expr | None:
    """v with e = 0; None if none is found.

    >>> from sympy import symbols
    >>> a, v = symbols("a v", positive=True)
    >>> _root(a * v - 1, v), _root(v**2 - a, v)
    (1/a, sqrt(a))
    """
    slope = e.diff(v)
    if slope == 0:
        return None
    root = _inverse(e, v, S.Zero) if slope.has(v) else _powers(-e.subs(v, 0) / slope)
    return None if root is None or root.has(*_SINGULAR) else root


def _eliminated(equations: Sequence[Expr], unknowns: Sequence[Symbol]) -> dict[Symbol, Expr] | None:
    """The unknowns with all equations = 0, one after the other, linear ones
    first; None if that fails (solve on the system may not end).

    >>> from sympy import symbols
    >>> x, w, s, t = symbols("x w s t", positive=True)
    >>> _eliminated([x * w - s, x - t], [x, w]) == {x: t, w: s / t}
    True
    """
    if not unknowns:
        return {}
    steps = []
    for k, e in enumerate(equations):
        inside = [f for f in e.atoms(AppliedUndef, Derivative) if f.has(*unknowns)]
        for v in unknowns:
            if e.has(v) and not any(f.has(v) for f in inside):
                others = sum(e.has(u) for u in unknowns)
                steps.append(((e.diff(v).has(v), others, e.count_ops(), k, str(v)), k, v))
    for _, k, v in sorted(steps, key=lambda step: step[0])[:_TRIES]:
        root = _root(equations[k], v)
        if root is None:
            continue
        rest = [
            powsimp(expand(_powers(e.subs(v, root)))) for j, e in enumerate(equations) if j != k
        ]
        if any(e == 0 or e.has(*_SINGULAR) for e in rest):
            continue
        values = _eliminated(rest, [u for u in unknowns if u != v])
        if values is not None:
            return {**values, v: _powers(root.subs(values, simultaneous=True))}
    return None


def _marked(E: Expr, new: Pair, names: tuple[Symbol, Symbol]) -> Expr:
    """E with the names of the coordinates as arguments of its functions;
    derivatives stay (d f(s)/dx would be 0).

    >>> from sympy import Function, symbols
    >>> x, w, p, s, t = symbols("x w p s t")
    >>> f = Function("f")
    >>> _marked(f(x * p) - w * f(p), (p, x * p), (s, t))
    -w*f(s) + f(t)
    >>> _marked(f(x).diff(x) + f(x), (x, p), (s, t))
    f(s) + Derivative(f(x), x)
    """
    name = dict(zip(new, names, strict=True))
    functions = {f: f.func(*(name.get(a, a) for a in f.args)) for f in E.atoms(AppliedUndef)}
    return E.xreplace({**functions, **{d: d for d in E.atoms(Derivative)}})


def _surface(
    marked: Expr, jet: Jet, new: Pair, names: tuple[Symbol, Symbol]
) -> tuple[Expr, Expr, Expr] | None:
    """x, y, p on E = 0 by the coordinates new = (s, t), None if they are not
    found or do not satisfy E = 0 (another branch of a root).

    >>> from sympy import Function, symbols
    >>> x, w, p, s, t = symbols("x w p s t", positive=True)
    >>> f = Function("f")
    >>> _surface(w - x * p - f(t), (x, w, p), (x, p), (s, t))
    (s, s*t + f(t), t)
    """
    values: dict[Symbol, Expr] = {}
    equations = [marked]
    for a, name in zip(new, names, strict=True):
        if a in jet:
            values[a] = name
        else:
            equations.append(a - name)
    equations = [e.subs(values) for e in equations]
    found = _eliminated(equations, [v for v in jet if v not in values])
    if found is None:
        return None
    values.update(found)
    if any(v.has(*jet, *_SINGULAR) for v in values.values()):
        return None
    for e in equations:
        on_surface = e.subs(values, simultaneous=True)
        if on_surface != 0 and not _vanishes(on_surface.as_ordered_terms()):
            return None
    return values[jet[0]], values[jet[1]], values[jet[2]]


def _short(e: Expr) -> Expr:
    """e with common factors cancelled, or e itself where that is longer.

    >>> from sympy import symbols
    >>> s, t = symbols("s t", positive=True)
    >>> _short((s**2 - t**2) / (s - t)), _short((s**5 - 1) / (s - 1))
    (s + t, (s**5 - 1)/(s - 1))
    """
    e = _plain(_powers(e))
    if e.count_ops() > _SIMPLIFY_OPS:
        return e
    try:
        shorter = _powers(cancel(e))
    except (NotImplementedError, PolynomialError):
        return e
    return min(e, shorter, key=lambda z: z.count_ops())


def _contact(surface: tuple[Expr, Expr, Expr], v: Symbol) -> Expr:
    """Y_v - P X_v, 0 where it vanishes numerically.

    >>> from sympy import symbols
    >>> s, t = symbols("s t", positive=True)
    >>> _contact((s, s * t, t), s), _contact((s, s * t, t), t)
    (0, s)
    """
    X, Y, P = surface
    terms = [Y.diff(v), -P * X.diff(v)]
    return S.Zero if _vanishes(terms) else terms[0] + terms[1]


def _along(
    K: Expr,
    names: tuple[Symbol, Symbol],
    constant: Symbol,
    quadrature: Callable,
    relation: bool = False,
) -> Expr | Eq | None:
    """s(t) with ds/dt = K, or the relation int ds/A - int B dt = C1 where
    this is not solved for s because of an integral or an arbitrary function
    (relation: in every case); None if K has neither form.

    >>> from sympy import symbols
    >>> s, t, C1 = symbols("s t C1", positive=True)
    >>> _along(s / t, (s, t), C1, lambda e, v: e.integrate(v))
    t*exp(C1)
    >>> from sympy import Function, Integral
    >>> _along(Function("g")(s), (s, t), C1, Integral)
    Eq(-Integral(1, t) + Integral(1/g(s), s), C1)
    """
    s, t = names
    if (separated := _separated(K, s, t)) is not None:
        A, B = separated
        # exp(1 - F(s)): the number goes to B
        number, A = expand_power_exp(A).as_independent(s, as_Add=False)
        A, B = powsimp(A), powsimp(expand_power_exp(B) * number)
        left = quadrature(1 / A, s)
        factor = left.as_independent(s, as_Add=False)[0]
        if factor.free_symbols and not left.has(Integral):
            # (2 - n) (C1 + ...) in a root with exponent 1/(2 - n) is not split
            left, B = left / factor, B / factor
        right = quadrature(B, t) + constant
        if left.has(Integral, AppliedUndef):
            return Eq(left - quadrature(B, t), constant)
    elif (linear := _linear_in(K, s)) is not None:
        left, a, b = linear
        a, b = _short(a), _short(b)
        factor = _powers(exp(-quadrature(a, t)))
        right = (quadrature(_powers(b * factor), t) + constant) / factor
    else:
        return None
    value = Dummy("v", positive=True)
    if (root := _inverse(left, s, value)) is None:
        # left < 0 for all s > 0, as for int ds/s**2
        root, right = _inverse(-left, s, value), -right
    if relation and separated is not None and (root is None or root.has(Abs)):
        return Eq(left - quadrature(B, t), constant)
    return None if root is None else _powers(root.subs(value, right))


def _constant_pair(marked: Expr, new: Pair, names: tuple[Symbol, Symbol], p: Symbol) -> Expr | None:
    """F(C1, t(x, y)) for E = F(s, t), p eliminated from s = C1 (or t = C1),
    C1 written as s (or t); None if s and t are not both constant on the
    solutions, or s = C1 is not solved for p.

    >>> from sympy import Function, symbols
    >>> x, w, p, s, t = symbols("x w p s t", positive=True)
    >>> F = Function("F")
    >>> _constant_pair(F(s, t), (p, w - x * p), (s, t), p)
    F(s, -s*x + w)
    """
    for k in (0, 1):
        root = _root(new[k] - names[k], p)
        if root is not None and not root.has(p):
            other = _powers(expand(new[1 - k].subs(p, root)))
            return marked.subs(names[1 - k], other)
    return None


def _in_involution(new: Pair, x: Symbol, w: Symbol, p: Symbol) -> bool:
    """Whether s and t are constant on the same curves with dy = p dx: the
    contact bracket vanishes.

    >>> from sympy import symbols
    >>> x, w, p = symbols("x w p", positive=True)
    >>> _in_involution((p, w - x * p), x, w, p), _in_involution((p, x), x, w, p)
    (True, False)
    """
    s, t = new
    return _vanishes(
        [(s.diff(x) + p * s.diff(w)) * t.diff(p), -(t.diff(x) + p * t.diff(w)) * s.diff(p)]
    )


def _in_tangent(E: Expr, x: Symbol, z: Symbol, sign: int) -> Expr | None:
    """E(x) = c R(z) or R(z), where c = cos x, z = tan x (sign = 1) or c =
    cosh x, z = tanh x (sign = -1): R; None if E is not of this form.

    >>> from sympy import cos, cosh, exp, sin, symbols
    >>> x, z = symbols("x z")
    >>> _in_tangent(cos(x) + 2 * sin(x), x, z, 1), _in_tangent(exp(x) + cosh(x), x, z, -1)
    (2*z + 1, z + 2)
    """
    c = Dummy("c", positive=True)
    if sign == 1:
        values = {sin(x): z * c, cos(x): c}
    else:
        values = {sinh(x): z * c, cosh(x): c, exp(x): (1 + z) * c, exp(-x): (1 - z) * c}
    E = expand(E.xreplace(values))
    if E.has(x):
        return None
    by_power: dict[Expr, Expr] = {}
    for term in Add.make_args(E):
        factor, power = term.as_independent(c, as_Add=False)
        by_power[power] = by_power.get(power, S.Zero) + factor
    degrees = [power.as_base_exp()[1] if power != 1 else S.Zero for power in by_power]
    if not all(d.is_Integer and (d - degrees[0]) % 2 == 0 for d in degrees):
        return None
    odd = degrees[0] % 2
    square = 1 / (1 + sign * z**2)
    terms = zip(by_power.values(), degrees, strict=True)
    return cancel(sum(factor * square ** ((d - odd) / 2) for factor, d in terms))


def _combinations(E: Expr, x: Symbol, sign: int) -> list[Pair]:
    """(1, 0), (0, 1) and the a, b of factors a cos x + b sin x in E, a cosh x
    + b sinh x or exponentials for sign = -1.

    >>> from sympy import cosh, exp, symbols
    >>> x, a, p = symbols("x a p")
    >>> _combinations(p * (a * exp(x) + exp(-x)), x, -1)
    [(1, 0), (0, 1), (a + 1, a - 1)]
    """
    found = [(S.One, S.Zero), (S.Zero, S.One)]
    z = Dummy("z")
    sums = {f for m in E.atoms(Mul) for f in m.args if f.is_Add and f.free_symbols >= {x}}
    for f in sorted(sums, key=str):
        R = _in_tangent(f, x, z, sign)
        if R is not None and R.is_polynomial(z) and R.diff(z, 2) == 0:
            pair = (R.subs(z, 0), R.diff(z))
            if not any(e.has(x, AppliedUndef) for e in pair) and 0 not in pair:
                found.append(pair)
    return found


def _frame(
    square: bool, sign: int, pair: Pair, names: tuple[Symbol, Symbol]
) -> tuple[Expr, Expr] | None:
    """A, B with a A + b B = s and A**2 + sign B**2 = t (square), or the values
    themselves; None if a**2 + sign b**2 = 0.

    >>> from sympy import S, symbols
    >>> s, t = symbols("s t", positive=True)
    >>> _frame(True, 1, (S(1), S(0)), (s, t))
    (s, -sqrt(-s**2 + t))
    """
    s, t = names
    if not square:
        return s, t
    a, b = pair
    norm = expand(a**2 + sign * b**2)
    if norm == 0:
        return None
    other = sqrt(expand(sign * (norm * t - s**2)))
    return (a * s + sign * b * other) / norm, sign * (b * s - a * other) / norm


def _tangent(
    E: Expr, values: tuple[dict[Expr, Expr], dict[Symbol, Expr]], x: Symbol, sign: int
) -> Expr | None:
    """tan x (tanh x for sign = -1) from E = 0, values: for the arguments of
    the arbitrary functions and for y, p; None if it is not found.

    >>> from sympy import Function, cos, sin, symbols
    >>> x, w, p, s = symbols("x w p s", positive=True)
    >>> f = Function("f")
    >>> _tangent(p - f(w) * cos(x), ({w: s}, {p: sin(x)}), x, 1)
    f(s)
    """
    arguments, on_frame = values
    z = Dummy("z")
    inside = {f: f.func(*(arguments.get(v, v) for v in f.args)) for f in E.atoms(AppliedUndef)}
    R = _in_tangent(E.xreplace(inside).subs(on_frame, simultaneous=True), x, z, sign)
    root = None if R is None else _root(fraction(R)[0], z)
    return None if root is None or root.has(x, z) else root


def _framed(E: Expr, jet: Jet, names: tuple[Symbol, Symbol]) -> Iterator[tuple[Expr, Expr, Expr]]:
    """X, Y and ds/dt for E with functions of p**2 + y**2, A = p cos x + y sin x
    or B = p sin x - y cos x, or of p**2 - y**2, A = p cosh x - y sinh x or
    B = p sinh x - y cosh x. With A, B instead of y, p the curves with
    dy = p dx are those with tan(x) dA = dB (tanh(x) in the second case).

    >>> from sympy import Function, cosh, symbols
    >>> x, w, p, s, t = symbols("x w p s t", positive=True)
    >>> f = Function("f")
    >>> E = p - f(p**2 - w**2) * cosh(x)
    >>> next(_framed(E, (x, w, p), (s, t)))[2]
    1/(2*f(t))
    """
    x, w, p = jet
    s, t = names
    arguments = {a for f in E.atoms(AppliedUndef) for a in f.args}
    for sign, c, d in ((1, cos(x), sin(x)), (-1, cosh(x), sinh(x))):
        A, B, square = p * c + sign * w * d, p * d - w * c, p**2 + sign * w**2
        if square in arguments:
            tries = [(pair, _frame(True, sign, pair, names)) for pair in _combinations(E, x, sign)]
        elif A in arguments:
            tries = [((S.Zero, S.One), (t, s))]
        elif B in arguments:
            tries = [((S.One, S.Zero), (s, t))]
        else:
            continue
        for (k, l), frame in tries:
            if frame is None:
                continue
            a, b = frame
            values = ({square: t, A: a, B: b}, {p: a * c + sign * b * d, w: a * d - b * c})
            root = _tangent(E, values, x, sign)
            if root is None:
                continue
            if square in arguments:
                K = (k + l * root) / (2 * (a + sign * root * b))
            else:
                K = root if A in arguments else 1 / root
            X = atan(root) if sign == 1 else atanh(root)
            yield X, (a * root - b) / sqrt(1 + sign * root**2), _powers(cancel(K))


def _polar(
    E: Expr, jet: Jet, constant: Symbol, quadrature: Callable[[Expr, Symbol], Expr]
) -> Curve | None:
    """The curve for E with x p - y or x + y p proportional to
    sqrt(p**2 + 1), in polar coordinates r, a: these are r sin(b) and
    r cos(b) times that root, b the angle between the radius and the tangent,
    r da/dr = tan(b). Solved where sin(b) or cos(b) depends on r only or on a
    only; None for other E. One root of two: b > 0 for a given sin(b), b < 0
    for cos(b).

    >>> from sympy import Function, Integral, sqrt, symbols
    >>> x, w, p, C1 = symbols("x w p C1", positive=True)
    >>> f = Function("f")
    >>> E = x * p - w - f(x**2 + w**2) * sqrt(p**2 + 1)
    >>> _polar(E, (x, w, p), C1, lambda e, t: Integral(e, t))[1]
    _r*cos(C1 + Integral(f(_r**2)/(_r*sqrt(_r**2 - f(_r**2)**2)), _r))
    """
    x, w, p = jet
    if not E.has(sqrt(p**2 + 1)):
        return None
    r, a = Dummy("r", positive=True), Dummy("a", positive=True)
    m, q = Dummy("m", positive=True), Dummy("q", positive=True)
    E = E.xreplace({sqrt(p**2 + 1): m}).replace(
        lambda e: e.is_Pow and e.base == x**2 + w**2, lambda e: r ** (2 * e.exp)
    )
    E = E.xreplace({x**2 + w**2: r**2})
    on_circle = {x: r * cos(a), w: r * sin(a)}
    E = E.xreplace({f: f.xreplace(on_circle) for f in E.atoms(AppliedUndef)})
    for sine, value in ((True, x * p - q * m), (False, (q * m - x) / p)):
        height = _root(cancel(E.subs(w, value) / m), q)
        if height is None or height.has(x, p, m):
            continue
        ratio = _powers(expand(height / r))
        if ratio.has(r) and ratio.has(a):
            continue
        if ratio.has(r):
            legs = (height, sqrt(r**2 - height**2))
            tangent = legs[0] / legs[1] if sine else -legs[1] / legs[0]
            angle = constant + quadrature(tangent / r, r)
            return Curve(r, r * cos(angle), r * sin(angle))
        cotangent = sqrt(1 - ratio**2) / ratio
        radius = constant * exp(quadrature(cotangent if sine else -1 / cotangent, a))
        return Curve(a, radius * cos(a), radius * sin(a))
    return None


def _by_frame(
    E: Expr, jet: Jet, constant: Symbol, quadrature: Callable[[Expr, Symbol], Expr]
) -> Curve | None:
    """contact_solution by _framed.

    >>> from sympy import Function, Integral, cosh, symbols
    >>> x, w, p, C1 = symbols("x w p C1", positive=True)
    >>> f, g = symbols("f g", cls=Function)
    >>> A = p * cosh(x) - w * sinh(x)
    >>> _by_frame(p - f(p**2 - w**2) * g(A) * cosh(x), (x, w, p), C1, Integral).relation
    Eq(-Integral(1/(2*f(_t)), _t) + Integral(g(_s), _s), C1)
    """
    names = (Dummy("s", positive=True), Dummy("t", positive=True))
    s, t = names
    for X, Y, K in _framed(E, jet, names):
        of_t = _along(K, names, constant, quadrature)
        if isinstance(of_t, Eq):
            return Curve(t, X, Y, s, of_t)
        if of_t is not None:
            return Curve(t, X.subs(s, of_t), Y.subs(s, of_t))
    return None


def _by_coordinates(
    E: Expr, jet: Jet, constant: Symbol, quadrature: Callable[[Expr, Symbol], Expr]
) -> Curve | None:
    """contact_solution by the coordinates _pairs, see the module.

    >>> from sympy import Function, Integral, symbols
    >>> x, w, p, C1 = symbols("x w p C1", positive=True)
    >>> f, g = symbols("f g", cls=Function)
    >>> curve = _by_coordinates(x - f(p) * g(x * p - w), (x, w, p), C1, Integral)
    >>> curve.x, curve.relation
    (f(_t)*g(_s), Eq(-Integral(f(_t), _t) + Integral(1/g(_s), _s), C1))
    """
    names = (Dummy("s", positive=True), Dummy("t", positive=True))
    with_relation = None
    for new in _pairs(_arguments(E, jet), jet, _bases(E, jet)):
        marked = _marked(E, new, names)
        if marked.has(*jet):
            surface = _surface(marked, jet, new, names)
            curve = (
                None
                if surface is None
                else _on_surface(surface, (new[0], *names), jet, constant, quadrature)
            )
        elif _in_involution(new, *jet):
            relation = _constant_pair(marked, new, names, jet[2])
            values = dict.fromkeys(names, constant)
            curve = None if relation is None else Curve(None, relation.subs(values), S.Zero)
        else:
            continue
        if curve is not None and curve.relation is None:
            return curve
        # one parameter may do with other coordinates
        with_relation = with_relation or curve
    return with_relation


def _on_surface(
    surface: tuple[Expr, Expr, Expr],
    names: tuple[Expr, Symbol, Symbol],
    jet: Jet,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Curve | None:
    """The curve on X, Y, P(s, t) with dY = P dX, names = (s(x, y, p), s, t).

    >>> from sympy import Function, Integral, symbols
    >>> x, w, p, s, t, C1 = symbols("x w p s t C1", positive=True)
    >>> f = Function("f")
    >>> _on_surface((s, s * t + f(t), t), (x, s, t), (x, w, p), C1, Integral)[:3]
    (None, w, C1*x + f(C1))
    """
    X, Y, _ = surface
    first, s, t = names
    along_s, along_t = _contact(surface, s), _contact(surface, t)
    if along_s == 0:
        # t = C1; the relation where s is x or y
        X, Y = X.subs(t, constant), Y.subs(t, constant)
        if first == jet[0]:
            return Curve(None, jet[1], Y.subs(s, jet[0]))
        if first == jet[1]:
            return Curve(None, jet[0], X.subs(s, jet[1]))
        return Curve(s, X, Y)
    if along_t == 0:
        of_t: Expr | Eq | None = constant
    else:
        of_t = _along(_short(-along_t / along_s), (s, t), constant, quadrature)
    if of_t is None:
        return None
    if isinstance(of_t, Eq):
        return Curve(t, X, Y, s, of_t)
    return Curve(t, _powers(X.subs(s, of_t)), _powers(Y.subs(s, of_t)))


def contact_solution(
    E: Expr,
    jet: Jet,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Curve | None:
    """The general solution of E(x, w, p) = 0, p = w': a curve or
    a relation in x and w; None if no pair of
    coordinates gives one, or no arbitrary function holds p.

    >>> from sympy import Function, Integral, symbols
    >>> x, w, p, C1 = symbols("x w p C1")
    >>> f = Function("f")
    >>> def integral(e, t):
    ...     return Integral(e, t).doit()
    >>> contact_solution(w - x * p - f(p), (x, w, p), C1, integral)
    Curve(parameter=None, x=w, y=C1*x + f(C1), second=None, relation=None)
    >>> contact_solution(f(p) - w, (x, w, p), C1, integral)[1:3]
    (C1 + Integral(Derivative(f(_t), _t)/_t, _t), f(_t))
    """
    positive = {v: Dummy(v.name, positive=True) for v in {*jet, constant} | E.free_symbols}
    back = {q: v for v, q in positive.items()}
    plain = (positive[jet[0]], positive[jet[1]], positive[jet[2]])
    C = positive[constant]
    E = E.xreplace(positive)
    curve = _polar(E, plain, C, quadrature)
    if curve is None:
        curve = _by_frame(E, plain, C, quadrature)
    if curve is None:
        curve = _by_coordinates(E, plain, C, quadrature)
    if curve is None:
        return None
    relation = None if curve.relation is None else curve.relation.xreplace(back)
    return curve._replace(x=curve.x.xreplace(back), y=curve.y.xreplace(back), relation=relation)
