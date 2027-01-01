"""Equations y'' = A x**(N - 1) y**(M - 1) y'**l (y + k x y') (handbook 2.6.3; #276).

For k N = M, l != 1 they have the first integral y'**(1 - l) = K x**N y**M + C with K =
(1 - l) A/N. Its solutions are known for N + M = 0 (homogeneous), as a Riccati equation
with Bessel functions, as an Abel equation of the handbook's table (abel_table), and where
q = x y'**(1/(N + 1)) separates the variables. Without a first integral: l = 1, k = -1
by Lambert's function of w = x y'/y, and l = 0, N = 1, M = -1 by a linear equation.
Each method also for x and y exchanged."""

from collections.abc import Callable, Iterator
from typing import NamedTuple

from sympy import (
    Add,
    Dummy,
    Expr,
    Integral,
    LambertW,
    Mul,
    Rational,
    S,
    Symbol,
    besselj,
    bessely,
    cancel,
    exp,
    expand,
    factor_terms,
    hyper,
    sqrt,
)

from delierium.emden_fowler import emden_fowler_parameters
from delierium.ode_classes import Curve, abel_table_curves

__all__ = ["LinearFactor", "linear_factor", "linear_factor_curves"]

type Constants = tuple[Symbol, Symbol]


class LinearFactor(NamedTuple):
    """y'' = A x**(N - 1) y**(M - 1) y'**l (y + k x y')."""

    A: Expr
    N: Expr
    M: Expr
    l: Expr
    k: Expr


def linear_factor(rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol) -> LinearFactor | None:
    """The parameters of y'' = rhs (w0 = y, w1 = y'), None for another equation.

    >>> from sympy import symbols
    >>> x, w0, w1, A = symbols("x w0 w1 A")
    >>> tuple(linear_factor(A * w0 * w1**2 / x - 3 * A * w1**3, x, w0, w1))
    (A, 0, 1, 2, -3)
    >>> linear_factor(A * w0 * w1 + A * x * w1**3, x, w0, w1) is None
    True
    """
    coefficients: dict[tuple[Expr, ...], Expr] = {}
    for term in Add.make_args(expand(rhs)):
        if (parameters := emden_fowler_parameters(term, x, w0, w1)) is None:
            return None
        exponents = tuple(cancel(e) for e in parameters[1:])
        coefficients[exponents] = coefficients.get(exponents, S.Zero) + parameters[0]
    terms = tuple(coefficients.items())
    if len(terms) != 2:
        return None
    for ((n, m, l), A), ((n1, m1, l1), B) in (terms, terms[::-1]):
        if all(cancel(e) == 0 for e in (n1 - n - 1, m1 - m + 1, l1 - l - 1)):
            return LinearFactor(A, cancel(n + 1), m, l, cancel(B / A))
    return None


def _exchanged(f: LinearFactor) -> LinearFactor:
    """x <-> y.

    >>> A = Symbol("A")
    >>> tuple(_exchanged(LinearFactor(A, S(2), S(-4), S(2), S(-2))))
    (2*A, -4, 2, 0, -1/2)
    """
    return LinearFactor(-f.A * f.k, f.M, f.N, cancel(2 - f.l), 1 / f.k)


def _homogeneous(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """N + M = 0: y' = g(y/x), in t = y/x."""
    C1, C2 = constants
    r = Dummy("rho", positive=True)
    power = cancel(1 / (1 - f.l))
    # both signs of an even root
    for sign in (1, -1) if power.is_Rational and power.q % 2 == 0 else (1,):
        slope = sign * (_factor(f) * r**f.M + C1) ** power
        x = C2 * exp(Integral(1 / (slope - r), (r, t)))
        yield t, x, t * x


def _factor(f: LinearFactor) -> Expr:
    """K of the first integral."""
    return cancel((1 - f.l) * f.A / f.N)


def _bessel(s: Expr, c: Expr, j: Expr, constant: Symbol, x: Symbol) -> Expr:
    """U'/U for U'' - s/x U' + c x**j U = 0, j != -2."""
    z = 2 * sqrt(c) / (j + 2) * x ** cancel((j + 2) / 2)
    nu = cancel((1 + s) / (j + 2))
    if cancel(2 * nu).is_odd:
        # elementary functions
        J, Y = (besselj(order, z).expand(func=True) for order in (nu, -nu))
    else:
        J, Y = besselj(nu, z), bessely(nu, z)
    U = x ** cancel((1 + s) / 2) * (J + constant * Y)
    return U.diff(x) / U


def _riccati(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """y' = K x**N y**2 + C, or y' = u**2 with u = K x**N y + C, in t = x."""
    C1, C2 = constants
    K, N = _factor(f), f.N
    if (f.l, f.M) == (0, 2) and N != -2:
        yield t, t, -_bessel(N, K * C1, N, C2, t) / (K * t**N)
    if (f.l, f.M) == (Rational(1, 2), 1) and N != -1:
        u = -_bessel(2 * N, -K * C1 * N, N - 1, C2, t) / (K * t**N)
        yield t, t, (u - C1) / (K * t**N)


def _table(phi: Expr, xi: Symbol, constant: Symbol, t: Symbol) -> Iterator[tuple[Expr, Expr]]:
    """Curves xi, w in t with w w' - w = phi(xi)."""
    for tau, X, W in abel_table_curves(phi, xi, constant):
        yield X.subs(tau, t), W.subs(tau, t)


def _abel(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """Abel equations w w' - w = C1 xi**e of the table, C a function of C1 for l = 0
    and M = 1/2 (w = sqrt(y)) or M = -1 (w = y), and for l = -1, M = 1 (y' = x**(N/2) w)."""
    C1, C2 = constants
    K, N, xi = _factor(f), f.N, Dummy("xi")
    if (f.l, f.M) == (0, Rational(1, 2)) and N != -1:
        for X, W in _table(C1 * xi ** cancel(-N / (N + 1)), xi, C2, t):
            yield t, (2 * (N + 1) * X / K) ** cancel(1 / (N + 1)), W**2
    elif (f.l, f.M) == (0, -1) and N != -1:
        for X, W in _table(C1 * xi**N, xi, C2, t):
            yield t, X * (C1 / K) ** cancel(1 / (N + 1)), W
    elif (f.l, f.M) == (-1, 1) and N != -2:
        e = cancel(-(2 + 3 * N) / (2 + N))
        C = -K / N * C1 * (K / (N + 2)) ** e
        for X, W in _table(C1 * xi**e, xi, C2, t):
            x = ((N + 2) * X / K) ** cancel(2 / (N + 2))
            yield t, x, W**2 / K - C / (K * x**N)


def _root(X: Expr, c: Expr) -> Expr:
    """sqrt(X**2 + c) for a curve of the table: X = e (P - Q) with 4 e**2 P Q = c, then it
    is e (P + Q)."""
    sums = [e for e in Mul.make_args(X) if e.is_Add and len(e.args) == 2]
    if len(sums) != 1:
        return sqrt(X**2 + c)
    P, Q = sums[0].args
    return X / sums[0] * (P - Q)


def _abel_with_root(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """y'**2 = K x**N y**-2 + C: w = x y'/y as a function of z = y'**2/C satisfies an
    Abel equation; with z/(z - 1) = q**2 and xi = (1 - N) q + N/(2 q) it is the canonical
    one for a function phi of xi and the root s of xi**2 - 2 N (1 - N)."""
    if (f.l, f.M) != (-1, -2) or f.N in (1, 2):
        return
    C1, C2 = constants
    K, N, xi = _factor(f), f.N, Dummy("xi")
    c, square = -2 * N * (1 - N), 4 * (1 - N) ** 2
    phi = 2 * xi + (2 * xi**2 + c - square) / sqrt(xi**2 + c)
    for X, W in _table((N * (2 - N) / (4 * square) * phi).expand(), xi, C2, t):
        root = _root(X, c)
        for sign in (1, -1):
            q = factor_terms(X + sign * root) / (2 * (1 - N))
            v = W + N / 2 * (q - 1 / q)
            x = (K / C1**2 * v**2) ** cancel(1 / (2 - N))
            yield t, x, x * sqrt(C1) * sqrt(q**2 - 1) / v


def _separated(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """M = 1, y'**(-N/(N + 1)) = K x**N y + C: in q = x y'**(1/(N + 1)) q' = x**(-N - 1)
    q**(N + 1) (C - K q**(N + 1)/N), in t = q."""
    N = f.N
    if f.M != 1 or N == -1 or cancel(f.l - (2 * N + 1) / (N + 1)) != 0:
        return
    C1, C2 = constants
    K, r = _factor(f), Dummy("rho", positive=True)
    power = N * (C2 + Integral(1 / (r ** (N + 1) * (C1 - K * r ** (N + 1) / N)), (r, t)))
    yield t, (-power) ** cancel(-1 / N), (t**-N + C1 * power) / K


def _lambert(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """l = 1, k = -1: v = A x**N y**M with v exp(v) = C w**N (1 - w)**(-N - M) in
    t = w = x y'/y, and w' = w (1 - w) (1 + v)/x."""
    if (f.l, f.k) != (1, -1) or f.M == 0:
        return
    C1, C2 = constants
    r = Dummy("rho", positive=True)
    v = LambertW(C1 * t**f.N * (1 - t) ** cancel(-f.N - f.M))
    x = C2 * exp(Integral(1 / (r * (1 - r) * (1 + v.subs(t, r))), (r, t)))
    yield t, x, (v / (f.A * x**f.N)) ** (1 / f.M)


def _linear(f: LinearFactor, constants: Constants, t: Symbol) -> Iterator[Curve]:
    """l = 0, M = -1, k != -1. N = 1: in t = y' + k A x/y (1 + k) A x'' = t x' - k/(1 + k) x
    and y = (1 + k) A x'. N = -1 is that equation in 1/x and y/x."""
    A, N, M, l, k = f
    if (l, M) != (0, -1) or N not in (1, -1) or k == -1:
        return
    if N == -1:
        image = LinearFactor(A * (1 + k), S.One, M, l, cancel(-k / (1 + k)))
        for tau, x, y in _linear(image, constants, t):
            yield tau, 1 / x, y / x
        return
    C1, C2 = constants
    a, z = cancel(-k / (2 * (1 + k))), t**2 / (2 * A * (1 + k))
    x = C1 * hyper([a], [Rational(1, 2)], z)
    x += C2 * t * hyper([a + Rational(1, 2)], [Rational(3, 2)], z)
    yield t, x, (1 + k) * A * x.diff(t)


_WITH_INTEGRAL = (_riccati, _abel, _abel_with_root, _separated)
_WITHOUT: tuple[Callable[[LinearFactor, Constants, Symbol], Iterator[Curve]], ...] = (
    _lambert,
    _linear,
)


def linear_factor_curves(form: LinearFactor, constants: Constants) -> Iterator[list[Curve]]:
    """Curves (t, x, y) of the solutions, those in one list hold together; signs and
    branches are tried: to be checked.

    >>> A, C1, C2 = Symbol("A"), Symbol("C1"), Symbol("C2")
    >>> form = LinearFactor(A, S(1), S(-1), S(3), S(-1))
    >>> [[str(y / x) for t, x, y in curves] for curves in linear_factor_curves(form, (C1, C2))]
    [['p', 'p']]
    """
    t = Symbol("p")
    exact = form.N != 0 and form.l != 1 and cancel(form.k * form.N - form.M) == 0
    if form.k == -1 and cancel(form.N + form.M) == 0 and form.l != 1:
        # a rational g is left to the symmetries: shorter solutions
        if form.l not in (0, 2) or not form.M.is_Integer:
            yield list(_homogeneous(form, constants, t))
        return
    for method in (*_WITH_INTEGRAL, *_WITHOUT) if exact else _WITHOUT:
        for curve in method(form, constants, t):
            yield [curve]
        for tau, x, y in method(_exchanged(form), constants, t):
            yield [(tau, y, x)]
