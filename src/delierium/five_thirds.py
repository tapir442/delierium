"""Equations y'' = (a x**2 + b x + c) y**(-5/3) + k y**(-1/3) (handbook 2.7.1, 2.8.1; #276).

With a parameter t, y = (dx/dt)**(3/2), the equation is 3/2 (x' x''' - x''**2/2) = a x**2 +
b x + c + k x'**2; differentiated it is linear: x'''' = 2/3 (2 a x + b + 2 k x''). The
equation itself is one relation for the four constants of x(t), and t can be shifted, so that
two remain. Also with coefficients f L**(-10/3), k L**(-8/3) for a linear L(x), by X = 1/L,
and with x and y exchanged."""

from collections.abc import Iterator
from typing import NamedTuple

from sympy import (
    Dummy,
    Expr,
    Poly,
    Pow,
    Rational,
    S,
    Symbol,
    cancel,
    cos,
    exp,
    expand,
    factor,
    sin,
    sqrt,
)

from delierium.ode_classes import Curve

__all__ = ["five_thirds_curves"]


class _Form(NamedTuple):
    """w'' = (a X**2 + b X + c) w**(-5/3) + k w**(-1/3), X = 1/(p x + q), y = (p x + q) w;
    for p = 0 x and y themselves."""

    a: Expr
    b: Expr
    c: Expr
    k: Expr
    p: Expr
    q: Expr


def _coefficients(rhs: Expr, y: Symbol) -> tuple[Expr, Expr] | None:
    """f and g of rhs = f y**(-5/3) + g y**(-1/3), f != 0.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _coefficients((x + y ** Rational(4, 3)) / y ** Rational(5, 3), y)
    (x, 1)
    """
    u = Dummy("u", positive=True)
    product = expand(rhs.subs(y, u**3) * u**5)
    f = product.subs(u, 0)
    g = expand((product - f) / u**4)
    return None if f == 0 or f.has(u, S.NaN, S.ComplexInfinity) or g.has(u) else (f, g)


def _polynomial(f: Expr, x: Symbol, degree: int) -> list[Expr] | None:
    """The coefficients of a polynomial of at most the degree, from the lowest on.

    >>> x = Symbol("x")
    >>> _polynomial(x + 2, x, 2), _polynomial(1 / x, x, 2)
    ([2, 1, 0], None)
    """
    if not f.is_polynomial(x):
        return None
    polynomial = Poly(f, x)
    if polynomial.degree() > degree:
        return None
    return [factor(polynomial.nth(i)) for i in range(degree + 1)]


def _form(rhs: Expr, x: Symbol, y: Symbol) -> _Form | None:
    """The equation y'' = rhs as one with polynomials.

    >>> from sympy import symbols
    >>> x, y, A, B = symbols("x y A B")
    >>> f = A * x ** Rational(-7, 3) + B * x ** Rational(-10, 3)
    >>> _form(f * y ** Rational(-5, 3), x, y)
    _Form(a=B, b=A, c=0, k=0, p=1, q=0)
    """
    found = _coefficients(rhs, y)
    if found is None:
        return None
    f, g = found
    polynomial, constant = _polynomial(f, x, 2), _polynomial(g, x, 0)
    if polynomial and constant:
        c, b, a = polynomial
        return _Form(a, b, c, constant[0], S.Zero, S.One)
    X = Dummy("X", positive=True)
    bases = {e.base for e in (f + g).atoms(Pow) if not e.exp.is_integer and e.base.has(x)}
    for base in sorted(bases, key=str):
        linear = _polynomial(base, x, 1)
        if linear is None:
            continue
        q, p = linear
        old = (1 / X - q) / p
        f_new = expand(expand(_in_root(f, x, base, old, X)) * X ** Rational(-4, 3) / p**2)
        g_new = expand(expand(_in_root(g, x, base, old, X)) * X ** Rational(-8, 3) / p**2)
        polynomial, constant = _polynomial(f_new, X, 2), _polynomial(g_new, X, 0)
        if polynomial and constant:
            c, b, a = polynomial
            return _Form(a, b, c, constant[0], p, q)
    return None


def _in_root(f: Expr, x: Symbol, base: Expr, old: Expr, X: Symbol) -> Expr:
    """f for x = old, where base = 1/X.

    >>> x, X = Symbol("x"), Symbol("X", positive=True)
    >>> _in_root(x * sqrt(2 * x + 1), x, 2 * x + 1, (1 / X - 1) / 2, X)
    (-1/2 + 1/(2*X))/sqrt(X)
    """
    return f.subs(base, 1 / X).subs(x, old)


def _cases(a: Expr, k: Expr) -> Iterator[str]:
    """The cases of the roots r of r**4 - 4/3 k r**2 - 4/3 a that the signs of a and k allow:
    two of them real, none real or imaginary, all real, all imaginary.

    >>> list(_cases(Symbol("a"), S.Zero)), list(_cases(S(-1), S(2)))
    (['two', 'complex'], ['real'])
    """
    discriminant = expand(k**2 + 3 * a)
    if not a.is_nonpositive:
        yield "two"
    if a.is_positive:
        return
    if not discriminant.is_positive:
        yield "complex"
    if k != 0 and not discriminant.is_negative:
        if not k.is_negative:
            yield "real"
        if not k.is_positive:
            yield "imaginary"


def _complete(form: _Form, t: Symbol, C1: Symbol, C2: Symbol) -> list[Expr]:
    """x(t) for a != 0: u = x + b/(2 a) solves u'''' = (M - N) u'' + M N u, M, N = 2/3
    (sqrt(k**2 + 3 a) +- k). With a product P of the constants of exp(+-sqrt(M) t) the
    relation is 4 (M P + N Q) = -d/sqrt(k**2 + 3 a), Q that of exp(+-sqrt(-N) t).

    >>> t, C1, C2 = Symbol("t"), Symbol("C1"), Symbol("C2")
    >>> form = _Form(S(3), S.Zero, S.Zero, S.Zero, S.Zero, S.One)
    >>> len(_complete(form, t, C1, C2))
    1
    """
    a, b, c, k = form[:4]
    d = factor(c - b**2 / (4 * a))
    root = sqrt(factor(k**2 + 3 * a))
    M, N = 2 * (root + k) / 3, 2 * (root - k) / 3
    r = d / root
    result = []
    for case in _cases(a, k):
        if case == "two":
            up, P = exp(sqrt(M) * t), -(r + N * C1**2) / (4 * M)
            # for d = 0 the second is the first for -t
            for sign in (1, -1) if d != 0 else (1,):
                result.append(sign * (up + P / up) + C1 * cos(sqrt(N) * t + C2))
        elif case == "complex":
            # the roots are +-(alpha +- I beta)
            half = sqrt(-a / 3)
            alpha, beta = sqrt(half + k / 3), sqrt(half - k / 3)
            h2 = -4 * (k**2 + 3 * a) / 9  # (2 alpha beta)**2
            P = factor(d / (3 * h2)) / C1 - (2 * k / (3 * sqrt(factor(h2)))) * C2
            wave = P * cos(beta * t) + C2 * sin(beta * t)
            result.append(C1 * exp(alpha * t) * cos(beta * t) + exp(-alpha * t) * wave)
        elif case == "real":
            up, other = exp(sqrt(M) * t), exp(sqrt(-N) * t)
            P = -(r / 4 + N * C1 * C2) / M
            for sign in (1, -1):
                result.append(sign * (up + P / up) + C1 * other + C2 / other)
        else:
            amplitude = sqrt((r + N * C1**2) / -M)
            result.append(amplitude * cos(sqrt(-M) * t) + C1 * cos(sqrt(N) * t + C2))
    return [u - b / (2 * a) for u in result]


def _incomplete(form: _Form, t: Symbol, C1: Symbol, C2: Symbol) -> list[Expr]:
    """x(t) for a = 0, b != 0: x'''' = 2/3 (b + 2 k x'')."""
    _, b, c, k = form[:4]
    if k == 0:
        return [b * t**4 / 36 + C1 * t**2 + C2 * t - (3 * C1**2 + c) / b]
    constant = c + 3 * b**2 / (16 * k**2)
    product = Rational(16, 3) * k**2
    up = exp(2 * sqrt(k / 3) * t)
    waves = (
        (C1 * up + C2 / up, C1 * C2),
        (C1 * cos(2 * sqrt(-k / 3) * t + C2), C1**2 / 4),
    )
    return [wave - b * t**2 / (4 * k) - (constant + product * P) / b for wave, P in waves]


def five_thirds_curves(
    rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol, constants: tuple[Symbol, Symbol]
) -> list[Curve]:
    """Curves (t, x, y) with y'' = rhs in the jet symbols w0 = y, w1 = y', [] if rhs is not
    of the form, or it is autonomous. Each is real for some values of the parameters, and the
    powers hold on one branch: to be checked.

    >>> from sympy import symbols
    >>> x, w0, w1, c, C1, C2 = symbols("x w0 w1 c C1 C2")
    >>> five_thirds_curves((x + c) * w0 ** Rational(-5, 3), x, w0, w1, (C1, C2))[0][1]
    -3*C1**2 + C1*p**2 + C2*p - c + p**4/36
    """
    swapped = rhs.has(w1)
    if swapped:
        y_form = cancel(rhs / w1**3)
        if y_form.has(w1):
            return []
        form = _form(-y_form, w0, x)
    else:
        form = _form(rhs, x, w0)
    if form is None or form.a == 0 == form.b:
        return []
    t = Symbol("p")
    points = (_complete if form.a != 0 else _incomplete)(form, t, *constants)
    result: list[Curve] = []
    for X in points:
        Y = X.diff(t) ** Rational(3, 2)
        if form.p != 0:
            X, Y = (1 / X - form.q) / form.p, Y / X
        result.append((t, Y, X) if swapped else (t, X, Y))
    return result
