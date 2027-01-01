"""Equations y'' = f(y) x**k y'**l h(y') with functions like exp, sinh, sin in f (handbook
2.7.2 - 2.7.5; #276), for which a power or a root of the slope is the new function.

With p = y' and dz = f(y) dy the equation is p**(1 - l) dp/dz = x**k; differentiated, with
dx/dz = 1/(p f), it is one of second order for P = p**(2 - l) as a function of z. For exp it
is an Emden-Fowler equation, for the other functions P'' = K q**n P**(-2 n - 3) with a
quadratic q(z), which P = sqrt(q) v, dT = dz/q makes autonomous. All of them also for x as
a function of y."""

from collections.abc import Iterator
from typing import NamedTuple

from sympy import (
    Dummy,
    E,
    Expr,
    Integral,
    LambertW,
    Mul,
    Rational,
    S,
    Symbol,
    acos,
    acosh,
    asin,
    asinh,
    cancel,
    cos,
    cosh,
    coth,
    exp,
    factor,
    log,
    powdenest,
    sin,
    sinh,
    sqrt,
    tan,
    tanh,
    together,
)

from delierium.emden_fowler import (
    emden_fowler_parameters,
    emden_fowler_path,
    emden_fowler_slope_curves,
)
from delierium.ode_classes import Curve

__all__ = ["slope_variable_curves"]

type Constants = tuple[Symbol, Symbol]


class _Kind(NamedTuple):
    """A quadratic q(z) in T, dT = dz/q: z, 1/sqrt(q), -q(0) q''/2 and dP/dz =
    a v + b dv/dT for P = sqrt(q) v."""

    z: Expr
    root: Expr
    linear: int
    a: Expr
    b: Expr


_T = Dummy("T", real=True)
_KINDS = {
    "1 + z**2": _Kind(tan(_T), cos(_T), -1, sin(_T), cos(_T)),
    "1 - z**2": _Kind(tanh(_T), cosh(_T), 1, -sinh(_T), cosh(_T)),
    "z**2 - 1": _Kind(-coth(_T), -sinh(_T), 1, cosh(_T), -sinh(_T)),  # T < 0
}

# f(u): f = q**(-n), z = int f du, u in T, and n
_FUNCTIONS = {
    (cosh, S(-2)): ("1 - z**2", _T, -1),
    (sinh, S(-2)): ("z**2 - 1", _T, -1),
    (cos, S(-2)): ("1 + z**2", _T, -1),
    (sin, S(-2)): ("1 + z**2", _T + S.Pi / 2, -1),
    (cosh, S.One): ("1 + z**2", asinh(tan(_T)), Rational(-1, 2)),
    (sinh, S.One): ("z**2 - 1", acosh(-coth(_T)), Rational(-1, 2)),
    (cos, S.One): ("1 - z**2", asin(tanh(_T)), Rational(-1, 2)),
    (sin, S.One): ("1 - z**2", acos(-tanh(_T)), Rational(-1, 2)),
}


class _Point(NamedTuple):
    """T, P and dP/dz of a solution of P'' = K q**n P**(-2 n - 3) for the parameter v."""

    v: Symbol
    T: Expr
    P: Expr
    slope: Expr


def _solutions(name: str, K: Expr, m: Expr, constants: Constants) -> list[_Point]:
    """The solutions of P'' = K q**n P**m, m = -2 n - 3, for q by its name: v'' =
    linear v + K v**m for P = sqrt(q) v, by its first integral.

    >>> from sympy import symbols
    >>> K, C1, C2 = symbols("K C1 C2")
    >>> points = _solutions("1 + z**2", K, S(-2), (C1, C2))
    >>> 1 / points[0].T.diff(points[0].v) ** 2 == C1 - 2 * K / points[0].v - points[0].v ** 2
    True
    """
    C1, C2 = constants
    v, rho = Symbol("p"), Dummy("rho", positive=True)
    kind = _KINDS[name]
    power = log(v) if m == -1 else v ** (m + 1) / (m + 1)
    square = C1 + kind.linear * v**2 + 2 * K * power
    integral = Integral(1 / sqrt(square.subs(v, rho)), (rho, v))
    result = []
    for sign in (1, -1):
        T = C2 + sign * integral
        slope = kind.a * v + kind.b * sign * sqrt(square)
        result.append(_Point(v, T, (v / kind.root).subs(_T, T), slope.subs(_T, T)))
    return result


class _Form(NamedTuple):
    """y'' = A x**k p**l rest, rest the product of the other powers base**e."""

    A: Expr
    k: Expr
    l: Expr
    m: Expr
    rest: list[tuple[Expr, Expr]]


def _form(rhs: Expr, x: Symbol, y: Symbol, p: Symbol) -> _Form | None:
    """The powers of x, y and p in rhs (positive symbols), and the other factors, each
    a function of one of them; None for another rhs.

    >>> x, y, p = (Symbol(s, positive=True) for s in "xyp")
    >>> _form(3 * x * cosh(y) * sqrt(p), x, y, p)
    _Form(A=3, k=1, l=1/2, m=0, rest=[(cosh(y), 1)])
    >>> _form(exp(x + y), x, y, p) is None
    True
    """
    A, product = rhs.as_independent(x, y, p, as_Add=False)
    powers = {x: S.Zero, y: S.Zero, p: S.Zero}
    rest = []
    for f in Mul.make_args(product):
        base, e = f.as_base_exp()
        if base in powers:
            powers[base] += e
        else:
            rest.append((base, e))
    if any(n.has(x, y, p) for n in powers.values()):
        return None
    if any(len((base**e).free_symbols & set(powers)) != 1 for base, e in rest):
        return None
    return _Form(A, powers[x], powers[p], powers[y], rest)


def _linear_argument(u: Expr, y: Symbol) -> tuple[Expr, Expr] | None:
    """a and b of u = a y + b.

    >>> y, a, b = Symbol("y"), Symbol("a"), Symbol("b")
    >>> _linear_argument(a * y + b, y)
    (a, b)
    """
    a = u.diff(y)
    return None if a == 0 or a.has(y) else (a, cancel(u - a * y))


def _by_function(
    form: _Form, y: Symbol, constants: Constants
) -> Iterator[list[tuple[_Point, Expr, Expr]]]:
    """The solutions of y'' = A x f(a y + b) y'**l, l = 2 + 1/m, for a power f of a
    hyperbolic or trigonometric function: the points with x and y."""
    if form.k != 1 or form.m != 0 or form.l == 2 or len(form.rest) != 1:
        return
    ((base, e),) = form.rest
    entry = _FUNCTIONS.get((base.func, e))
    if entry is None or (argument := _linear_argument(base.args[0], y)) is None:
        return
    name, u, n = entry
    m = cancel(-1 / (2 - form.l))
    if m != -2 * n - 3:
        return
    a, b = argument
    K = (2 - form.l) * form.A / a**2
    scale = a / ((2 - form.l) * form.A)
    yield [
        (point, scale * point.slope, (u.subs(_T, point.T) - b) / a)
        for point in _solutions(name, K, m, constants)
    ]


def _by_exponential(form: _Form, y: Symbol, constants: Constants) -> Iterator[list[Curve]]:
    """y'' = A x**k exp(a y + b) y'**l by z = exp(a y): P'' = K/z P**(-1/(2 - l)) P'**(1 -
    1/k); not k = 1, l = 3, which is linear in x."""
    if form.k == 0 or form.m != 0 or form.l == 2 or len(form.rest) != 1:
        return
    if (form.k, form.l) == (1, 3):
        return
    ((base, e),) = form.rest
    if base != E or (argument := _linear_argument(e, y)) is None:
        return
    a, b = argument
    k, l = form.k, form.l
    c = (2 - l) * form.A * exp(b) / a
    parameters = (k * c ** (1 / k) / a, S.NegativeOne, cancel(-1 / (2 - l)), cancel(1 - 1 / k))
    path = emden_fowler_path(parameters)
    yield [
        (t, (slope / c) ** (1 / k), log(z) / a)
        for t, z, _, slope in emden_fowler_slope_curves(parameters, path, constants)
    ]


def _by_separation(form: _Form, y: Symbol, constants: Constants) -> Iterator[list[Curve]]:
    """y'' = A x**k exp(a y + b) y': with u = a x y' and t = A x**(k + 1) exp(a y + b) it is
    (k + 1 + u) du/u = (1 + t) dt/t, so that t exp(t) = C1 u**(k + 1) exp(u), and then
    dx/x = du/(u (1 + t))."""
    if form.l != 1 or form.m != 0 or form.k in (0, -1) or len(form.rest) != 1:
        return
    ((base, e),) = form.rest
    if base != E or (argument := _linear_argument(e, y)) is None:
        return
    a, b = argument
    C1, C2 = constants
    u, rho = Symbol("p"), Dummy("rho", positive=True)
    t = LambertW(C1 * u ** (form.k + 1) * exp(u))
    x = C2 * exp(Integral(1 / (rho * (1 + t.subs(u, rho))), (rho, u)))
    yield [(u, x, (log(t / (form.A * x ** (form.k + 1))) - b) / a)]


def _by_root(form: _Form, y: Symbol, p: Symbol, constants: Constants) -> Iterator[list[Curve]]:
    """y'' = A x**(-1/2) exp(a y + b) y' sqrt(c y' + d): with s = sqrt(c y' + d), z =
    exp(a y) it is z'' = K/(z (s**2 - d)), x = (c A exp(b) z'/(2 a))**2."""
    exponents = [e for base, e in form.rest if base == E]
    roots = [base for base, e in form.rest if e == Rational(1, 2) and base.has(p)]
    half = Rational(-1, 2)
    if (form.k, form.l, form.m) != (half, 1, 0) or len(form.rest) != 2:
        return
    if len(exponents) != 1 or len(roots) != 1:
        return
    of_y, of_p = _linear_argument(exponents[0], y), _linear_argument(roots[0], p)
    if of_y is None or of_p is None or of_p[1] == 0:
        return
    (a, b), (c, d) = of_y, of_p
    A = form.A * exp(b)
    # y' = (s**2 - d)/c > 0 for positive symbols
    sign = -1 if c.could_extract_minus_sign() else 1
    K = sign * 2 * a / (c * A**2)
    if d.could_extract_minus_sign():
        if sign == -1:
            return  # y' < 0 for positive symbols
        name, d = "1 + z**2", -d
    else:
        name = "z**2 - 1" if sign == 1 else "1 - z**2"
    yield [
        (point.v, (c * A * point.slope / (2 * a)) ** 2 / d, log(point.P) / a)
        for point in _solutions(name, K, S.NegativeOne, constants)
    ]


def _by_angle(form: _Form, p: Symbol, constants: Constants) -> Iterator[list[Curve]]:
    """y'' = A x**(-1/2) y**(-2) sqrt(c y'**2 + d): with y' = r sinh(u) (cosh, sin), xi =
    sqrt(x) it is u'' = B xi f(u) u'**(3/2) with f = sinh (cosh, sin), y = sqrt(2 a/u')."""
    half = Rational(1, 2)
    if (form.k, form.l, form.m) != (-half, 0, -2) or len(form.rest) != 1:
        return
    ((base, e),) = form.rest
    c = base.diff(p, 2) / 2
    d = base.subs(p, 0)
    if e != half or c == 0 or d == 0 or c.has(p) or cancel(base - c * p**2 - d) != 0:
        return
    negative = c.could_extract_minus_sign(), d.could_extract_minus_sign()
    if negative == (True, True):
        return
    f = {(False, False): sinh, (False, True): cosh, (True, False): sin}[negative]
    c, d = (-e if e.could_extract_minus_sign() else e for e in (c, d))
    r = powdenest(sqrt(factor(d / c)), force=True)
    a = powdenest(sqrt(c), force=True) * form.A
    u = Dummy("u", positive=True)
    for sign in (1, -1):
        # u -> -u for a < 0
        root = sqrt(2 * sign * a)
        reduced = _Form(-4 * sign * r / root, S.One, Rational(3, 2), S.Zero, [(f(u), S.One)])
        for points in _by_function(reduced, u, constants):
            yield [(point.v, xi**2, root / point.P) for point, xi, _ in points]


def slope_variable_curves(
    rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol, constants: Constants
) -> Iterator[list[Curve]]:
    """Curves (t, x, y) with y'' = rhs in the jet symbols w0 = y, w1 = y', none if rhs is
    of none of the forms. The powers hold on one branch: to be checked.

    >>> from sympy import symbols
    >>> x, w0, w1, A, C1, C2 = symbols("x w0 w1 A C1 C2")
    >>> found = slope_variable_curves(A * x * w1 / cosh(w0) ** 2, x, w0, w1, (C1, C2))
    >>> [len(curves) for curves in found]
    [2]
    >>> list(slope_variable_curves(w0 * x, x, w0, w1, (C1, C2)))
    []
    """
    if emden_fowler_parameters(rhs, x, w0, w1) is not None:
        return
    X, Y, P = (Dummy(s, positive=True) for s in ("x", "y", "p"))
    direct = rhs.subs({x: X, w0: Y, w1: P}, simultaneous=True)
    exchanged = -(P**3) * rhs.subs({x: Y, w0: X, w1: 1 / P}, simultaneous=True)
    for e, swapped in ((direct, False), (exchanged, True)):
        form = _form(_split(e), X, Y, P)
        if form is None:
            continue
        for curves in _all_curves(form, Y, P, constants):
            yield [(t, b, a) for t, a, b in curves] if swapped else curves


def _split(e: Expr) -> Expr:
    """Each factor of a product over one denominator, so that powers of its positive
    symbols come out of the roots.

    >>> p, b = Symbol("p", positive=True), Symbol("b")
    >>> _split(p * sqrt(1 / p - b))
    sqrt(p)*sqrt(-b*p + 1)
    """
    factors = (f.as_base_exp() for f in Mul.make_args(e))
    return Mul(*((f if f == E else together(f)) ** n for f, n in factors))


def _all_curves(form: _Form, y: Symbol, p: Symbol, constants: Constants) -> Iterator[list[Curve]]:
    """The curves by each of the forms."""
    for points in _by_function(form, y, constants):
        yield [(point.v, a, b) for point, a, b in points]
    yield from _by_exponential(form, y, constants)
    yield from _by_separation(form, y, constants)
    yield from _by_root(form, y, p, constants)
    yield from _by_angle(form, p, constants)
