"""The first-order equation that remains of a second-order ODE with arbitrary
functions (partial=True, Polyanin-Zaitsev 2.9, #276).

* exact_integral: F(x, y, y') = C1 for an exact ODE, up to a factor m(y) or
  x m(y).
* remaining_equation: coordinates s(x, y), z(x, y, y') in which the ODE is
  E(s, z, dz/ds) = 0 (the first step of reduced_curves), where this equation
  or the second step is not solved.
"""

from collections.abc import Iterator, Sequence

from sympy import Add, Dummy, Expr, S, Symbol, exp, expand, sqrt
from sympy.core.function import AppliedUndef

from delierium.contact_curves import _eliminated, _marked, _root, _short
from delierium.function_arguments import _powers
from delierium.kernel_factors import _vanishes
from delierium.reduced_curves import (
    Jet,
    Pair,
    Quadrature,
    _cancelled,
    _candidates,
    _concrete,
    _elementary,
    _is_function_of,
    _simple_value,
    _squares,
    _total,
)

# a larger z: the elimination of x, y, y' may not end (PZ 2.9.1.16, 17)
_LARGE = 30


def _in_slope(second: Expr, jet: Jet) -> list[Expr] | None:
    """b_0, b_1, b_2 with second = b_0 + b_1 y' + b_2 y'**2, None if it is
    not of this form.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> _in_slope(x * p**2 + p * (y + 1), (x, y, p, q)), _in_slope(1 / p, (x, y, p, q))
    ([0, y + 1, x], None)
    """
    p = jet[2]
    second = expand(second)
    b = [second.coeff(p, k) for k in range(3)]
    if expand(second - b[0] - b[1] * p - b[2] * p**2) != 0:
        return None
    return b


def _antiderivative(e: Expr, v: Symbol, quadrature: Quadrature) -> Expr:
    """int e dv, short for sin, sinh, ... (reduced_curves._elementary).

    >>> from sympy import symbols, tan
    >>> v = symbols("v", positive=True)
    >>> _antiderivative(tan(v), v, lambda e, u: e.integrate(u))
    -log(cos(v))
    """
    found = _elementary(e, v)
    return quadrature(e, v) if found is None else found


def exact_integral(
    equation: Expr, second: Expr | None, jet: Jet, quadrature: Quadrature
) -> Expr | None:
    """F(x, y, y'), constant on the solutions of equation = 0 (y'' = second):
    m y' + G(x, y), m = exp(-int b_2 dy) or x times this, or int a dy' +
    G(x, y) for a(y') y'' + b_1 y' + b_0 = 0; None if there is none.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> f, jet = Function("f"), (x, y, p, q)
    >>> integral = lambda e, v: e.integrate(v)
    >>> second = -f(x) * p - f(x).diff(x) * y - y * p
    >>> exact_integral(q - second, second, jet, integral)  # 2.9.2.4
    p + y**2/2 + y*f(x)
    >>> exact_integral(q - p**2 / y - x, p**2 / y + x, jet, integral)
    """
    x, y, p, q = jet
    if second is None:
        return None
    lead = equation.diff(q)
    if lead.has(p) and not lead.has(x, y, q):
        b = _in_slope(equation.subs(q, 0), jet)
        if b is None or b[2] != 0:
            return None
        G = _potential(b[1], b[0], jet, quadrature)
        return None if G is None else _antiderivative(lead, p, quadrature) + G
    b = _in_slope(second, jet)
    if b is None or b[2].has(x):
        return None
    base = _powers(exp(-_antiderivative(b[2], y, quadrature)))
    for m in (base, x * base):
        G = _potential(expand(-m * b[1] - m.diff(x)), expand(-m * b[0]), jet, quadrature)
        if G is not None:
            return m * p + G
    return None


def _potential(by_y: Expr, by_x: Expr, jet: Jet, quadrature: Quadrature) -> Expr | None:
    """G(x, y) with G_y = by_y, G_x = by_x, None if there is none.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> integral = lambda e, v: e.integrate(v)
    >>> _potential(x, y + 1, (x, y, p, q), integral), _potential(x, x, (x, y, p, q), integral)
    (x*y + x, None)
    """
    x, y, *_ = jet
    if not _vanishes([by_y.diff(x).doit(), -by_x.diff(y).doit()]):
        return None
    # term by term: factors free of y stay outside of int dy
    G = S.Zero
    for term in Add.make_args(by_y):
        factor, rest = term.as_independent(y, as_Add=False)
        if rest.has(x):
            return None
        G += factor * _antiderivative(rest, y, quadrature)
    left = _short(expand(by_x - G.diff(x).doit()))
    if left.has(y):
        left = _short(left.subs(y, S.One).doit())
    return G + (_antiderivative(left, x, quadrature) if left != 0 else S.Zero)


def _shifted(second: Expr, jet: Jet, quadrature: Quadrature) -> list[Expr]:
    """y' - int b dy for the part b(y) of the coefficient of y' in y'': with
    this as z the term b(y) y' is gone (PZ 2.9.2.5).

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> f = Function("f")
    >>> _shifted(-(2 * y + f(x)) * p, (x, y, p, q), lambda e, v: e.integrate(v))
    [p + y**2]
    """
    x, y, p, _ = jet
    b = _in_slope(second, jet)
    if b is None:
        return []
    part = Add(*(t for t in Add.make_args(expand(b[1])) if t.has(y) and not t.has(x)))
    return [p - _antiderivative(part, y, quadrature)] if part != 0 else []


def _scaled(equation: Expr, jet: Jet) -> list[Expr]:
    """y exp(-a x) and y exp(a x) for the factors exp(a x) of the equation
    (PZ 2.9.6.34, 2.9.4.69).

    >>> from sympy import exp, symbols
    >>> x, y, p, q, a = symbols("x y p q a", positive=True)
    >>> _scaled(q - exp(a * x) * p, (x, y, p, q))
    [y*exp(-a*x), y*exp(a*x)]
    """
    x, y, p, _ = jet
    factors = [e for e in sorted(equation.atoms(exp), key=str) if e.has(x) and not e.has(y, p)]
    return [s for e in factors for s in (y / e, y * e)]


def _rates(second: Expr, s: list[Expr], jet: Jet) -> list[Expr]:
    """du/dx sqrt(c), the root of reduced_curves._squares, rational in y'.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> u = y / x
    >>> _rates(Function("f")(u) / (x * (x + 1) ** 2), [u], (x, y, p, q))  # 2.9.1.14
    [x*(x + 1)*(p/x - y/x**2)]
    """
    _, y, p, _ = jet
    found = []
    for u in s:
        rate = _total(u, jet, S.Zero)
        for square in _squares(second, [u], jet):
            c = _powers(square / rate**2)
            if not c.has(y, p):
                found.append(rate * _powers(sqrt(c)))
    return found


def _pairs(equation: Expr, second: Expr | None, jet: Jet, quadrature: Quadrature) -> Iterator[Pair]:
    """The coordinates s, z to try, x as s first.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> second = Function("F")(x, p + y)
    >>> next(_pairs(q - second, second, (x, y, p, q), lambda e, v: e.integrate(v)))
    (x, p + y)
    """
    x, y, p, q = jet
    of_s, of_z = _candidates(equation, second, jet, quadrature)
    if second is not None:
        of_z += _shifted(second, jet, quadrature) + _rates(second, of_s, jet)
    # y'/y, not a y'/y
    of_z = [z.as_independent(x, y, p, as_Add=False)[1] for z in of_z if not z.has(q)]
    of_z += [x * p, x * p / y, x * p - y]
    for s in dict.fromkeys((x, y, *of_s, y / x, *_scaled(equation, jet))):
        for z in dict.fromkeys(of_z):
            yield s, z


def _without(K: Expr, variables: Sequence[Symbol]) -> Expr:
    """K, known not to depend on the variables, without them: any value will
    do; cancelled first only where f(v) is in K or 1 gives 0/0.

    >>> from sympy import Function, symbols
    >>> x, s = symbols("x s", positive=True)
    >>> f = Function("f")
    >>> _without((s * x + x) / x, [x]), _without(f(x) * s / f(x), [x])
    (s + 1, s)
    """
    for v in variables:
        if not K.has(v):
            continue
        if any(f.has(v) for f in K.atoms(AppliedUndef)):
            K = _cancelled(K)
        fixed = K.subs(v, _simple_value(K, v))
        if fixed.has(S.NaN, S.ComplexInfinity, S.Infinity):
            K = _cancelled(K)
            fixed = K.subs(v, _simple_value(K, v))
        K = fixed
    return K


def _expressed(e: Expr, pair: Pair, names: tuple[Symbol, Symbol], jet: Jet) -> Expr | None:
    """e(x, y, y') as a function of s and z, the shortest form of the
    possible eliminations; None if it is none (_is_function_of) or the result
    does not agree numerically with e (another branch of a root).

    >>> from sympy import symbols
    >>> x, y, p, q, s, z = symbols("x y p q s z", positive=True)
    >>> _expressed(x**2 * p / y, (y / x, p), (s, z), (x, y, p, q))
    >>> _expressed(x * p / y + p, (y / x, p), (s, z), (x, y, p, q))
    z + z/s
    """
    x, y, p, _ = jet
    if pair[1].count_ops() > _LARGE or not _is_function_of(e, pair, jet):
        return None
    marked = _marked(e, pair, names)
    found = []
    for unknowns in ((y, p), (x, p), (x, y)):
        if all(w.has(*unknowns) for w in pair):
            values = _eliminated([w - n for w, n in zip(pair, names, strict=True)], unknowns)
            if values is None:
                continue
            K = _powers(marked.subs(values, simultaneous=True).doit())
            K = _without(K, (x, y, p))
            if K.has(x, y, p, S.NaN, S.ComplexInfinity, S.Infinity):
                continue
            K = _cancelled(K)
            there = K.subs(dict(zip(names, pair, strict=True)), simultaneous=True).doit()
            if _vanishes(_concrete([e, -there])):
                found.append(K)
    return min(found, key=lambda K: K.count_ops(), default=None)


def remaining_equation(
    equation: Expr,
    second: Expr | None,
    jet: Jet,
    names: tuple[Symbol, Symbol, Symbol],
    quadrature: Quadrature,
) -> tuple[Expr, Expr, Expr] | None:
    """s(x, y), z(x, y, y') and E(s, z, dz/ds), the ODE equation(x, y, y',
    y'') = 0 (y'' = second, or None if it is not solved for y'') in them,
    names for s, z and dz/ds; None if none are found.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, s, u, r = symbols("x y p q s u r", positive=True)
    >>> F, jet = Function("F"), (x, y, p, q)
    >>> integral = lambda e, v: e.integrate(v)
    >>> remaining_equation(q - F(y, p), F(y, p), jet, (s, u, r), integral)
    (y, p, r - F(s, u)/u)
    """
    _, y, p, q = jet
    r = names[2]
    for pair in _pairs(equation, second, jet, quadrature):
        s, z = pair
        ds, dz = _total(s, jet, S.Zero), _total(z, jet, S.Zero)
        if ds == 0 or not z.has(p):
            continue
        if second is not None:
            K = (dz + second * z.diff(p)) / ds
            value = _expressed(K, pair, names[:2], jet)
            if value is not None:
                return s, z, r - value
            continue
        E = equation.subs(q, (r * ds - dz) / z.diff(p))
        for factor in (S.One, y, y**2):
            value = _expressed(_powers(E / factor), pair, names[:2], jet)
            if value is not None:
                return s, z, value
    return None


def reduced_once(
    equation: Expr,
    jet: Jet,
    names: tuple[Symbol, Symbol, Symbol],
    quadrature: Quadrature,
) -> tuple[Expr, Expr, Expr] | Expr | None:
    """exact_integral, else remaining_equation, for positive x, y, y'.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, s, u, r = symbols("x y p q s u r")
    >>> f = Function("f")
    >>> integral = lambda e, v: e.integrate(v)
    >>> reduced_once(q - f(x) * p - f(x).diff(x) * y, (x, y, p, q), (s, u, r), integral)
    p - y*f(x)
    >>> reduced_once(q - f(x) * f(p), (x, y, p, q), (s, u, r), integral)
    (x, p, r - f(s)*f(u))
    """
    inner = tuple(Dummy(v.name, positive=True) for v in (*jet, *names))
    # exp(a x) is positive for a real parameter a
    real = {v: Dummy(v.name, real=True) for v in equation.free_symbols - {*jet}}
    forth = dict(zip((*jet, *names), inner, strict=True)) | real
    back = {new: old for old, new in forth.items()}
    equation = equation.subs(forth).doit()
    j, n = inner[:4], inner[4:]
    second = _root(equation, j[3])
    F = exact_integral(equation, second, j, quadrature)
    if F is not None:
        return F.subs(back)
    found = remaining_equation(equation, second, j, n, quadrature)
    return None if found is None else tuple(e.subs(back) for e in found)
