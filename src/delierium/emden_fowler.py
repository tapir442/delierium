"""Generalized Emden-Fowler equations y'' = A x**n y**m y'**l (handbook 2.3, 2.5).

Discrete transformations link them (#218, emden_fowler_path). The solutions are found
without the coefficient (#155, emden_fowler_curves): the equation at the end of a chain
of transformations is solved with a number for A, its curves are mapped back together
with their slope, by powers only, and A is put in at the end by a scaling."""

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass

from sympy import (
    Dummy,
    Expr,
    Integral,
    Rational,
    S,
    Symbol,
    Tuple,
    besseli,
    besselj,
    besselk,
    bessely,
    cancel,
    cos,
    cosh,
    exp,
    factor,
    log,
    powsimp,
    sin,
    sinh,
    sqrt,
)

from delierium.ode_classes import Curve

__all__ = [
    "emden_fowler_back",
    "emden_fowler_curves",
    "emden_fowler_image",
    "emden_fowler_parameters",
    "emden_fowler_path",
    "emden_fowler_slope_curves",
    "is_root",
    "modified_emden_fowler",
]


type EmdenFowler = tuple[Expr, Expr, Expr, Expr]


def emden_fowler_parameters(rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol) -> EmdenFowler | None:
    """A, n, m, l of a generalized Emden-Fowler equation y'' = A x**n y**m
    y'**l (rhs in the jet symbols w0 = y, w1 = y'), A != 0 free of x, y,
    y'; None if rhs is no such monomial.

    >>> from sympy import symbols
    >>> x, w0, w1, a = symbols("x w0 w1 a")
    >>> emden_fowler_parameters(a * x**2 * w1**3 / w0, x, w0, w1)
    (a, 2, -1, 3)
    >>> emden_fowler_parameters(w0 + x, x, w0, w1) is None
    True
    """
    if rhs == 0:
        return None
    coefficient, monomial = powsimp(rhs).as_independent(x, w0, w1, as_Add=False)
    powers = monomial.as_powers_dict()
    if set(powers) - {x, w0, w1} or any(e.has(x, w0, w1) for e in powers.values()):
        return None
    return coefficient, powers.get(x, S.Zero), powers.get(w0, S.Zero), powers.get(w1, S.Zero)


def modified_emden_fowler(
    rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol
) -> tuple[EmdenFowler, Expr] | None:
    """The parameters of y'' = A z**n y**m for a modified equation y'' = k y'/x + B x**j
    y**m (handbook 2.6.1), and the power k + 1 of z = x**(k + 1); None for another
    equation, for k = 0 or -1, and if n = 0 (not needed, solved by its symmetries).

    >>> from sympy import symbols
    >>> x, w0, w1, A = symbols("x w0 w1 A")
    >>> modified_emden_fowler(-2 * w1 / x + A * w0**2 / x**5, x, w0, w1)
    ((A, 1, 2, 0), -1)
    >>> modified_emden_fowler(-2 * w1 / x + A * w0**2 / x**4, x, w0, w1) is None
    True
    """
    k = cancel(rhs.diff(w1) * x)
    if k in (0, -1) or k.has(x, w0, w1):
        return None
    parameters = emden_fowler_parameters(factor(rhs.subs(w1, 0)), x, w0, w1)
    if parameters is None:
        return None
    B, j, m, _ = parameters
    power = cancel(k + 1)
    n = cancel((j - 2 * k) / power)
    return None if n == 0 else ((B / power**2, n, m, S.Zero), power)


def _swap(p: EmdenFowler) -> EmdenFowler:
    """x <-> y: x'' = -A t**m x**n x'**(3 - l) in t = y."""
    A, n, m, l = p
    return -A, m, n, 3 - l


def _projective(p: EmdenFowler) -> EmdenFowler | None:
    """x = 1/t, y = w/t for l = 0: w'' = A t**(-n - m - 3) w**m."""
    A, n, m, l = p
    return (A, cancel(-n - m - 3), m, l) if l == 0 else None


def _backlund_constant(p: EmdenFowler) -> Expr:
    A, n, _, l = p
    return (n + 1) / ((1 - l) * A)


def _backlund(p: EmdenFowler) -> EmdenFowler | None:
    """The Bäcklund transformation of order 3 (Zaitsev, Polyanin): X = y'**(1
    - l), Y = x**(n + 1), then Y' = c y**(-m), c = (n + 1)/((1 - l) A), and
    Y'' = A' X**(1/(1 - l)) Y**(-n/(n + 1)) Y'**((2 m + 1)/m)."""
    A, n, m, l = p
    if n == -1 or l == 1 or m == 0:
        return None
    c = _backlund_constant(p)
    new = -m * (n + 1) / (A**2 * (1 - l) ** 2) * c ** (-(2 * m + 1) / m)
    return new, cancel(1 / (1 - l)), cancel(-n / (n + 1)), cancel((2 * m + 1) / m)


_MAPS: dict[str, Callable[[EmdenFowler], EmdenFowler | None]] = {
    "S": _swap,
    "P": _projective,
    "B": _backlund,
}


def _autonomous_or_free(p: EmdenFowler) -> bool:
    return p[1] == 0 or p[2] == 0


def emden_fowler_path(
    p: EmdenFowler, depth: int = 8, end: Callable[[EmdenFowler], bool] = _autonomous_or_free
) -> list[tuple[str, EmdenFowler]] | None:
    """The shortest chain of discrete transformations (handbook 2.3, 2.5.2:
    the swap x <-> y, x = 1/t with y = w/t, and the Bäcklund transformation of
    order 3) from y'' = A x**n y**m y'**l to an autonomous (n = 0) or
    y-free (m = 0) equation, or to one with end(parameters): the steps with
    the parameters before each step.
    None if the equation is one already, or no chain of at most depth steps
    reaches one.

    >>> from sympy import symbols
    >>> A = symbols("A")
    >>> [s for s, _ in emden_fowler_path((A, S(1), Rational(-5, 3), S.Zero))]
    ['B', 'B', 'P']
    """

    if end(p):
        return None
    frontier: list[tuple[EmdenFowler, list[tuple[str, EmdenFowler]]]] = [(p, [])]
    seen = {p[1:]}
    for _ in range(depth):
        following = []
        for q, path in frontier:
            for name, step in _MAPS.items():
                r = step(q)
                if r is None or r[1:] in seen:
                    continue
                if end(r):
                    return [*path, (name, q)]
                seen.add(r[1:])
                following.append((r, [*path, (name, q)]))
        frontier = following
    return None


def emden_fowler_image(p: EmdenFowler, path: Sequence[tuple[str, EmdenFowler]]) -> EmdenFowler:
    """The parameters at the end of the path.

    >>> from sympy import symbols
    >>> A = symbols("A")
    >>> emden_fowler_image((A, S(-5), S(2), S.Zero), [("P", (A, S(-5), S(2), S.Zero))])
    (A, 0, 2, 0)
    """
    for name, q in path:
        result = _MAPS[name](q)
        assert result is not None
        p = result
    return p


def emden_fowler_back(curve: Curve, path: Sequence[tuple[str, EmdenFowler]]) -> Curve:
    """A solution curve (parameter, x, y) of the image equation mapped back
    along the path to one of the original equation.

    >>> from sympy import symbols
    >>> A, t = symbols("A t")
    >>> emden_fowler_back((t, t**2, t), [("S", (A, S(1), S(2), S.Zero))])
    (t, t, t**2)
    """
    tau, X, Y = curve
    for name, q in reversed(path):
        if name == "S":
            X, Y = Y, X
        elif name == "P":
            X, Y = 1 / X, Y / X
        else:
            _, n, m, _ = q
            slope = Y.diff(tau) / X.diff(tau)
            X, Y = Y ** (1 / (n + 1)), (slope / _backlund_constant(q)) ** (-1 / m)
    return tau, X, Y


@dataclass(frozen=True)
class SlopeCurve:
    """A curve x, y with its slope u = dy/dx, on which y'' = A x**n y**m y'**l holds."""

    x: Expr
    y: Expr
    u: Expr
    A: Expr


# curves with positive symbols for parts of them, and the values of these
type Ends = Iterator[tuple[SlopeCurve, dict[Expr, Expr]]]


def _back(curve: SlopeCurve, name: str, before: EmdenFowler) -> SlopeCurve:
    """The curve before the step name of the path; before: n, m, l there, whose
    coefficient is not used.

    >>> from sympy import symbols
    >>> t = symbols("t", positive=True)
    >>> _back(SlopeCurve(t, t**2, 2 * t, S(2)), "S", (S.One, S.Zero, S.Zero, S(3)))
    SlopeCurve(x=t**2, y=t, u=1/(2*t), A=-2)
    """
    x, y, u, A = curve.x, curve.y, curve.u, curve.A
    if name == "S":
        return SlopeCurve(y, x, 1 / u, -A)
    if name == "P":
        return SlopeCurve(1 / x, y / x, y - x * u, A)
    _, n, m, l = before
    c = -(n + 1) * A / m
    return SlopeCurve(
        powsimp(y ** (1 / (n + 1))),
        powsimp(u ** (-1 / m)),
        c * powsimp(x ** (1 / (1 - l))),
        c ** (1 - l) * (n + 1) / (1 - l),
    )


def _named_sums(curve: SlopeCurve, values: dict[Expr, Expr]) -> SlopeCurve:
    """The curve with a positive symbol for each sum in it, added to values: the
    roots of a power of a sum would give Abs.

    >>> t = Symbol("t", positive=True)
    >>> values = {}
    >>> _named_sums(SlopeCurve(t, t**2 - t, 2 * t - 1, S(2)), values)
    SlopeCurve(x=t, y=_sum, u=_sum, A=2)
    >>> list(values.values())
    [t**2 - t, 2*t - 1]
    """

    def name(e: Expr) -> Expr:
        if not e.is_Add:
            return e
        values[symbol := Dummy("sum", positive=True)] = e
        return symbol

    return SlopeCurve(name(curve.x), name(curve.y), name(curve.u), curve.A)


def _primitive(k: Expr, t: Symbol) -> Expr:
    """int t**k dt."""
    return log(t) if k == -1 else t ** (k + 1) / (k + 1)


def _ends(image: EmdenFowler, t: Symbol, constants: tuple[Symbol, Symbol]) -> Ends:
    """The solutions of y'' = K x**n y**m y'**l, K = 1 and -1, for n = 0 (t = y)
    or m = 0 (t = x), with positive symbols for the powers in them, and these."""
    _, n, m, l = image
    C1, C2 = constants
    rho, s, J = Dummy("rho", positive=True), Dummy("s", positive=True), Dummy("J", positive=True)
    # u**(k - 1) du = K t**e dt
    k, e = (2 - l, m) if n == 0 else (1 - l, n)
    for K in (S.One, S.NegativeOne):
        if k == 0:
            inner, slope = K * _primitive(e, t) + C1, exp(s)
        else:
            inner, slope = k * K * _primitive(e, t) + C1, s ** (1 / k)
        by_t = 1 / slope if n == 0 else slope
        integral = Integral(by_t.subs(s, inner.subs(t, rho)), (rho, t))
        # both signs of an even root; for the other k the sign is that of C1
        signs = (S.One, S.NegativeOne) if k == 2 else (S.One,)
        for sign in signs:
            other = C2 + sign * J
            x, y = (other, t) if n == 0 else (t, other)
            yield SlopeCurve(x, y, sign * slope, K), {s: inner, J: integral}


def _linear_ends(n: Expr, t: Symbol, constants: tuple[Symbol, Symbol]) -> Ends:
    """y'' = K x**n y, n != -2: Bessel functions of order 1/(n + 2)."""
    C1, C2 = constants
    nu = 1 / (n + 2)
    z = 2 * nu * t ** (1 / (2 * nu))
    s, d = Dummy("s", positive=True), Dummy("d", positive=True)
    for K, first, second in ((S.NegativeOne, besselj, bessely), (S.One, besseli, besselk)):
        y = sqrt(t) * (C1 * first(nu, z) + C2 * second(nu, z))
        yield SlopeCurve(t, s, d, K), {s: y, d: y.diff(t)}


def _five_thirds(t: Symbol, C2: Symbol) -> Ends:
    """y'' = K x**2 y**(-5/3) (2.3.1.9), K = -3/16 and 3/4, up to the scaling."""
    s, d = Dummy("s", positive=True), Dummy("d", positive=True)
    v = t + C2
    x = sin(t) * cosh(v) + cos(t) * sinh(v)
    values = {s: cos(t) * cosh(v), d: cos(t) * sinh(v) - sin(t) * cosh(v)}
    root = Rational(3, 2)
    yield SlopeCurve(x, s**root, root / 2 * d / sqrt(s), Rational(-3, 16)), values
    x = sinh(t) + cos(v)
    values = {s: cosh(t) - sin(v), d: sinh(t) - cos(v)}
    yield SlopeCurve(x, s**root, root * d / sqrt(s), Rational(3, 4)), values


def _minus_half(t: Symbol, C2: Symbol) -> Ends:
    """y'' = 16 x y**(-1/2) (2.3.1.11), up to the scaling."""
    s, d, e = (Dummy(k, positive=True) for k in "sde")
    a, b, c = C2 * sin(sqrt(3) * t), sqrt(3) * C2 * cos(sqrt(3) * t), exp(3 * t)
    values = {e: c + a, s: 2 * c - a + b, d: 4 * c - 2 * a - 2 * b}
    curve = SlopeCurve(exp(-t) * e, exp(-2 * t) * s**2, 2 * exp(-t) * d, S(16))
    yield curve, values


def _weierstrass(t: Symbol, C2: Symbol) -> Ends:
    """y'' = K x**(-15/7) y**2 (2.3.1.20), K = 6/49 and -6/49, up to the scaling;
    t is the Weierstrass function of T."""
    rho, T, s = (Dummy(k, positive=True) for k in ("rho", "T", "s"))
    for K in (S.One, S.NegativeOne):
        inner = K * (4 * t**3 - 1)
        slope = (3 * T**2 * t - K + T**3 * sqrt(inner)) / (7 * T**6)
        values = {s: T**2 * t - K, T: C2 + Integral(1 / sqrt(inner.subs(t, rho)), (rho, t))}
        yield SlopeCurve(T**7, T * s, slope, 6 * K / 49), values


_ROOTS = {
    (S(2), Rational(-5, 3), S.Zero): _five_thirds,
    (S.One, Rational(-1, 2), S.Zero): _minus_half,
    (Rational(-15, 7), S(2), S.Zero): _weierstrass,
}


def is_root(p: EmdenFowler) -> bool:
    """Whether the solutions of the equation are known here, though it is neither
    autonomous nor free of y.

    >>> A, n = Symbol("A"), Symbol("n")
    >>> is_root((A, n, S.One, S.Zero)), is_root((A, S(3), Rational(-5, 3), S.Zero))
    (True, False)
    """
    return p[1:] in _ROOTS or (p[2:] == (1, 0) and p[1] != -2)


def _all_ends(image: EmdenFowler, t: Symbol, constants: tuple[Symbol, Symbol]) -> Ends:
    """The solutions of the image, for the roots with one constant only."""
    if (root := _ROOTS.get(image[1:])) is not None:
        return root(t, constants[1])
    if is_root(image):
        return _linear_ends(image[1], t, constants)
    return _ends(image, t, constants)


def emden_fowler_curves(
    parameters: EmdenFowler,
    path: Sequence[tuple[str, EmdenFowler]] | None,
    constants: tuple[Symbol, Symbol],
) -> list[Curve]:
    """emden_fowler_slope_curves without the slope.

    >>> from sympy import symbols
    >>> A, C1, C2 = symbols("A C1 C2")
    >>> p = (A, S(-5), S(2), S.Zero)
    >>> curves = emden_fowler_curves(p, [("P", p)], (C1, C2))
    >>> len(curves)
    4
    """
    return [(t, x, y) for t, x, y, _ in emden_fowler_slope_curves(parameters, path, constants)]


def emden_fowler_slope_curves(
    parameters: EmdenFowler,
    path: Sequence[tuple[str, EmdenFowler]] | None,
    constants: tuple[Symbol, Symbol],
) -> list[tuple[Symbol, Expr, Expr, Expr]]:
    """Curves (t, x, y, y') with y'' = A x**n y**m y'**l, parameters = (A, n, m, l),
    by the solutions of the equation at the end of the path (emden_fowler_path), or
    for None of the path to a root (is_root); [] if there is none. The powers hold on
    one branch: to be checked.

    >>> from sympy import symbols
    >>> A, C1, C2 = symbols("A C1 C2")
    >>> t, x, y, slope = emden_fowler_slope_curves((A, S(1), S(1), S.Zero), None, (C1, C2))[0]
    >>> difference = y.diff(t) / x.diff(t) - slope
    >>> abs(difference.subs({A: 2, C1: 3, C2: 1, t: 2}).evalf()) < 1e-9
    True
    """
    if path is None:
        path = [] if is_root(parameters) else emden_fowler_path(parameters, end=is_root)
        if path is None:
            return []
    A, n, m, l = parameters
    image = emden_fowler_image(parameters, path)
    t = Symbol("p", positive=True)
    # x, y -> a x, b y with b**(1 - m - l) = a**(n + 2 - l) is a symmetry
    c = constants[0] if image[1:] in _ROOTS else S.One
    result = []
    for curve, values in _all_ends(image, t, constants):
        curve = _named_sums(curve, values)
        for name, before in reversed(path):
            curve = _named_sums(_back(curve, name, before), values)
        ratio = A / curve.A
        a, b = S.One, S.One
        if m + l != 1:
            b = ratio ** (1 / (1 - m - l))
        elif l - n != 2:
            a = ratio ** (1 / (l - n - 2))
        else:
            continue
        plain = Symbol("p")
        x, y = a * c ** (1 - m - l) * curve.x, b * c ** (n + 2 - l) * curve.y
        slope = y / x * curve.x * curve.u / curve.y
        found = Tuple(x, y, slope)
        while found.has(*values):
            found = found.xreplace(values)
        result.append((plain, *found.xreplace({t: plain})))
    return result
