"""Equations y'' = (a x**2 + b x + c) y**(-5/3) + k y**(-1/3) (handbook 2.7.1, 2.8.1; #276).

With a parameter t, y = (dx/dt)**(3/2), the equation is 3/2 (x' x''' - x''**2/2) = a x**2 +
b x + c + k x'**2; differentiated it is linear: x'''' = 2/3 (2 a x + b + 2 k x''). The
equation itself is one relation for the four constants of x(t), and t can be shifted, so that
two remain. Also with coefficients f L**(-10/3), k L**(-8/3) for a linear L(x), by X = 1/L,
and with x and y exchanged.

With A + B x**(-2/3) for the polynomial (and no k) x'''' = k x**(-5/3) is solved by its
projective symmetries."""

from collections.abc import Iterator
from typing import NamedTuple

from sympy import (
    Add,
    Dummy,
    Expr,
    Integral,
    Poly,
    Pow,
    Rational,
    S,
    Symbol,
    cancel,
    cos,
    cosh,
    coth,
    exp,
    expand,
    factor,
    sin,
    sinh,
    sqrt,
    tan,
    tanh,
)

from delierium.ode_classes import Curve

__all__ = ["five_thirds_curves"]


class _Form(NamedTuple):
    """w'' = (a X**2 + b X + c) w**(-5/3) + k w**(-1/3)."""

    a: Expr
    b: Expr
    c: Expr
    k: Expr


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


class _Image(NamedTuple):
    """w'' = f w**(-5/3) + g w**(-1/3) in X = 1/(p x + q), y = (p x + q) w; for p = 0 x and
    y themselves."""

    f: Expr
    g: Expr
    X: Symbol
    p: Expr
    q: Expr


def _images(rhs: Expr, x: Symbol, y: Symbol) -> Iterator[_Image]:
    """y'' = rhs itself and by X = 1/L for the linear L(x) with fractional powers in it.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> [i.p for i in _images((x + 1) ** Rational(-10, 3) * y ** Rational(-5, 3), x, y)]
    [0, 1]
    """
    found = _coefficients(rhs, y)
    if found is None:
        return
    f, g = found
    yield _Image(f, g, x, S.Zero, S.One)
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
        yield _Image(f_new, g_new, X, p, q)


def _form(image: _Image) -> _Form | None:
    """The image with polynomials as coefficients.

    >>> from sympy import symbols
    >>> x, y, A, B = symbols("x y A B")
    >>> f = A * x ** Rational(-7, 3) + B * x ** Rational(-10, 3)
    >>> [_form(i) for i in _images(f * y ** Rational(-5, 3), x, y)]
    [None, _Form(a=B, b=A, c=0, k=0)]
    """
    polynomial, constant = _polynomial(image.f, image.X, 2), _polynomial(image.g, image.X, 0)
    if not polynomial or not constant:
        return None
    c, b, a = polynomial
    return _Form(a, b, c, constant[0])


def _with_root(image: _Image) -> tuple[Expr, Expr] | None:
    """A and B, not 0, of an image w'' = (A + B X**(-2/3)) w**(-5/3).

    >>> from sympy import symbols
    >>> x, y, A, B = symbols("x y A B")
    >>> f = A * x ** Rational(-2, 3) + B * x ** Rational(-4, 3)
    >>> [_with_root(i) for i in _images(f * y ** Rational(-5, 3), x, y)]
    [None, (B, A)]
    """
    root = image.X ** Rational(-2, 3)
    terms = Add.make_args(expand(image.f))
    B = Add(*(cancel(t / root) for t in terms if t.has(image.X)))
    A = Add(*(t for t in terms if not t.has(image.X)))
    return None if image.g != 0 or 0 in (A, B) or B.has(image.X) else (factor(A), factor(B))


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
    >>> form = _Form(S(3), S.Zero, S.Zero, S.Zero)
    >>> len(_complete(form, t, C1, C2))
    1
    """
    a, b, c, k = form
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
    _, b, c, k = form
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


def _of_root(A: Expr, B: Expr, constants: tuple[Symbol, Symbol]) -> list[tuple[Symbol, Expr, Expr]]:
    """p, x and dx/dt for A + B x**(-2/3): x'''' = k x**(-5/3), k = -4/9 B, is invariant
    under the projective transformations of t. With dt = T dh, T = K/(q cosh(u)**2), du =
    c dh/q and q'(h)**2 = -2 q**3 + 2/3 k q + 4 c**2 it is solved by x = T**(3/2); the
    equation itself is A K = -27/2 c**2. Also with sinh, and with cos for an imaginary c;
    the parameter is q."""
    c, C2 = constants
    q, rho = Symbol("p"), Dummy("rho", positive=True)
    result = []
    for square, slope, sign_K, sign_c in (
        (cosh, tanh, -1, 1),
        (sinh, coth, 1, 1),
        (cos, lambda u: -tan(u), 1, -1),
    ):
        rate = sqrt(-2 * q**3 - Rational(8, 27) * B * q + sign_c * 4 * c**2)
        K = sign_K * 27 * c**2 / (2 * A)
        for sign in (1, -1):
            u = C2 + sign * c * Integral(1 / (rho * rate.subs(q, rho)), (rho, q))
            T = K / (q * square(u) ** 2)
            velocity = -3 * sqrt(T) * (sign * rate + 2 * c * slope(u)) / (2 * q)
            result.append((q, T ** Rational(3, 2), velocity))
    return result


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
        rhs = -cancel(rhs / w1**3)
        if rhs.has(w1):
            return []
        x, w0 = w0, x
    result: list[Curve] = []
    for image in _images(rhs, x, w0):
        for t, X, velocity in _image_curves(image, constants):
            Y = velocity ** Rational(3, 2)
            if image.p != 0:
                X, Y = (1 / X - image.q) / image.p, Y / X
            result.append((t, Y, X) if swapped else (t, X, Y))
        if result:
            break
    return result


def _image_curves(
    image: _Image, constants: tuple[Symbol, Symbol]
) -> list[tuple[Symbol, Expr, Expr]]:
    """The parameter, X and dX/dt."""
    if (coefficients := _with_root(image)) is not None:
        return _of_root(*coefficients, constants)
    form = _form(image)
    if form is None or form.a == 0 == form.b:
        return []
    t = Symbol("p")
    points = (_complete if form.a != 0 else _incomplete)(form, t, *constants)
    return [(t, X, X.diff(t)) for X in points]
