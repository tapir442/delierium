"""ODEs of known classes solved by transformations instead of symmetries
(#218; Polyanin-Zaitsev, Handbook of Exact Solutions for ODEs).

Riccati equations y' = P y**2 + Q y + R by a particular solution (handbook
0.1.4-2, 1.2): most equations of the handbook's section 1.2 are built
around a simple particular solution y0. With it, y = y0 + 1/v turns the
equation into the linear one v' = -(2 P y0 + Q) v - P, so

    y = y0 + mu / (C1 - int P mu dx),   mu = exp(int (2 P y0 + Q) dx),

two quadratures. y0 is sought as k b: b one of 1, x, 1/x and the terms
(without their constant factor) of Q/P, R/Q, sqrt(-R/P), P'/P, Q and R,
and the square roots of the terms of R/P; k a
constant solving the residual. The symmetry search of a Riccati equation
(an infinite algebra) is slow and often does not finish; the ansatz is
cheap.

Abel equations (handbook 0.1.4-4/5, 1.3, 1.4.1) by their invariants: y = u z
- s, xi = int f3 u**2 dx take y' = f3 y**3 + f2 y**2 + f1 y + f0 to z' = z**3
+ Phi(xi), and z = y + g, z = E w, xi = int F1/E dx take (y + g) y' = f2 y**2
+ f1 y + f0 to w w' - w = Phi(xi). Phi constant separates, Phi linear in xi
(second kind) makes the equation homogeneous. Whether Phi is constant or
linear follows from the coefficients without a quadrature.
"""

import random
from collections.abc import Callable, Sequence

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Integral,
    Mul,
    Poly,
    PolynomialError,
    Rational,
    S,
    Symbol,
    atan,
    cancel,
    exp,
    expand,
    fraction,
    log,
    powdenest,
    powsimp,
    simplify,
    solve,
    sqrt,
    together,
)
from sympy.core.function import AppliedUndef

from delierium.helpers import numeric_value, numerically_zero


def riccati_coefficients(rhs: Expr, w: Symbol) -> tuple[Expr, Expr, Expr] | None:
    """P, Q, R of rhs = P w**2 + Q w + R with P != 0, or None if rhs is no
    such polynomial in w.

    >>> from sympy import symbols
    >>> x, w = symbols("x w")
    >>> riccati_coefficients(x * w**2 + 1, w)
    (x, 0, 1)
    >>> riccati_coefficients(w**3, w) is None
    True
    """
    try:
        polynomial = Poly(expand(rhs), w)
    except PolynomialError:
        return None
    if polynomial.degree() != 2:
        return None
    P, Q, R = polynomial.all_coeffs()
    return P, Q, R


def _bases(P: Expr, Q: Expr, R: Expr, x: Symbol) -> list[Expr]:
    """The functions b of the ansatz y0 = k b, simplest first."""
    found = {S.One, x, 1 / x}
    if Q != 0:
        found.add(cancel(Q / P))
    sources = [Q / P, sqrt(-R / P), P.diff(x) / P, Q, R]
    if Q != 0:
        sources.insert(1, R / Q)
    for source in sources:
        for term in Add.make_args(expand(powsimp(source))):
            _, b = term.as_independent(x, as_Add=False)
            if b.has(x):
                found.add(b)
    for term in Add.make_args(expand(R / P)):
        _, b = term.as_independent(x, as_Add=False)
        if b.has(x):
            found.add(powdenest(sqrt(b), force=True))
    return sorted(found, key=lambda b: (b.count_ops(), str(b)))


def _vanishes(terms: Sequence[Expr]) -> bool:
    """sum(terms) == 0 at four random points (positive values near 1),
    relative to the size of the terms; an arbitrary function f(u) replaced
    by p + q exp(r u), p, q, r random. Exact tests (cancel) may not end on
    the coefficients of the handbook.

    >>> from sympy import Function, symbols
    >>> t = symbols("t")
    >>> f = Function("f")(t)
    >>> _vanishes([(t + 1) ** 2, -(t**2) - 2 * t - 1]), _vanishes([t, S.One])
    (True, False)
    >>> _vanishes([f.diff(t) * f, -(f**2).diff(t) / 2]), _vanishes([f, -f.diff(t)])
    (True, False)
    """
    rng = random.Random(1)

    def number() -> Rational:
        # near 1, not 1 (log(1) = 0): exp(lam x**2) at 9.7 has 400 digits,
        # and evalf loses the difference
        return Rational(rng.choice([k for k in range(31, 170) if k != 100]), 100)

    def concrete(f: AppliedUndef) -> Expr:
        return number() + number() * exp(number() * Add(*f.args))

    functions = set().union(*(e.atoms(AppliedUndef) for e in terms))
    if functions:
        replacement = {f: concrete(f) for f in sorted(functions, key=str)}
        terms = [e.subs(replacement).doit() for e in terms]
    variables = sorted(set().union(*(e.free_symbols for e in terms)), key=str)
    for _ in range(4):
        point = {v: number() for v in variables}
        values = [v for e in terms if (v := numeric_value(e, point)) is not None]
        if len(values) < len(terms):
            return False
        if not numerically_zero(sum(values, 0j), sum(abs(v) for v in values)):
            return False
    return True


def _independent(e: Expr, t: Symbol) -> bool:
    """Whether e does not depend on t: e(t) == e(s) at random points (no
    derivative, which makes e larger).

    >>> from sympy import cosh, sinh, symbols
    >>> t = symbols("t", positive=True)
    >>> _independent(cosh(t) ** 2 - sinh(t) ** 2, t), _independent(t, t)
    (True, False)
    """
    s = Dummy("s", positive=True)
    return _vanishes([e, -e.subs(t, s)])


def _constants(beta: Expr, gamma: Expr, t: Symbol) -> list[Expr]:
    """The constants k with k**2 + beta k + gamma = 0 for all t > 0: the
    roots if beta and gamma do not depend on t, else k = -gamma'/beta' (the
    derivative of the equation) if that does not.

    >>> from sympy import symbols
    >>> t = symbols("t", positive=True)
    >>> _constants(S(-3), S(2), t)
    [1, 2]
    >>> _constants(t, -2 * t - 4, t)
    [2]
    """
    if _independent(beta, t) and _independent(gamma, t):
        k = Dummy("k")
        return solve(k**2 + beta.subs(t, 1) * k + gamma.subs(t, 1), k)
    root = -gamma.diff(t) / beta.diff(t)
    if not _independent(root, t):
        return []
    value = _value(root, t)
    if value is None or not _vanishes([value**2, beta * value, gamma]):
        return []
    return [value]


def _value(e: Expr, t: Symbol) -> Expr | None:
    """The value of e, which does not depend on t, in closed form: e at t = 0
    (exp, sin, cosh, ... become numbers) or t = 1 after cancel, or e after
    cancel, else after
    simplify (slow on large expressions); None if none agrees with e
    numerically (log(0)).

    >>> from sympy import cosh, log, sinh, symbols
    >>> t, a = symbols("t a", positive=True)
    >>> _value(a * (cosh(t) ** 2 - sinh(t) ** 2), t)
    a
    >>> _value(a * log(t) / log(t), t)
    a
    """
    candidates = (
        lambda: cancel(e.subs(t, 0)),
        lambda: cancel(e.subs(t, 1)),
        lambda: cancel(e),
        lambda: simplify(e.subs(t, 1)),
    )
    for candidate in candidates:
        value = candidate()
        if not value.has(t, S.NaN, S.ComplexInfinity, S.Infinity) and _vanishes([value, -e]):
            return value
    return None


def riccati_particular(P: Expr, Q: Expr, R: Expr, x: Symbol) -> Expr | None:
    """A solution y0 = k b of y' = P y**2 + Q y + R (see the module), or None.
    With y0 = k b the equation is k**2 + beta k + gamma = 0, beta = (Q b -
    b')/(P b**2), gamma = R/(P b**2); no solve on it (it may not end on
    transcendental functions).

    >>> from sympy import symbols
    >>> x, a, n = symbols("x a n")
    >>> riccati_particular(S.One, S.Zero, a * n * x ** (n - 1) - a**2 * x ** (2 * n), x)
    a*x**n
    """
    if R == 0:
        return S.Zero
    # x > 0: x**n and x**(n - 1) related, sqrt(x**(2 n)) = x**n
    t = Dummy("x", positive=True)
    for b in _bases(P, Q, R, x):
        Pb, Qb, Rb, bb = (e.subs(x, t) for e in (P, Q, R, b))
        beta = (Qb * bb - bb.diff(t)) / (Pb * bb**2)
        gamma = Rb / (Pb * bb**2)
        for k in _constants(beta, gamma, t):
            y0 = simplify(k * b)
            # simplify may lose it (nan for acos(x)**m)
            if k != 0 and _vanishes([y0.diff(x), -P * y0**2, -Q * y0, -R]):
                return y0
    return None


def riccati_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    P: Expr,
    Q: Expr,
    R: Expr,
    x: Symbol,
    y: Expr,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y' = P y**2 + Q y + R, y a function of x, by a
    particular solution (see the module), or None if none is found;
    quadrature(f, x) is an antiderivative of f, an unevaluated integral where
    integrate fails.

    >>> from sympy import Function, integrate, symbols
    >>> x, c = symbols("x C1")
    >>> y = Function("y")(x)
    >>> riccati_solution(S.One, S.Zero, -2 / x**2, x, y, c, integrate)
    Eq(y(x), -2/x + 1/(x**4*(C1 + 1/(3*x**3))))
    """
    y0 = riccati_particular(P, Q, R, x)
    if y0 is None:
        return None
    mu = _exp_integral(2 * P * y0 + Q, x, quadrature)
    return Eq(y, y0 + mu / (constant - quadrature(simplify(P * mu), x)))


def _exp_integral(f: Expr, x: Symbol, quadrature: Callable[[Expr, Symbol], Expr]) -> Expr:
    """exp(int f dx), the integral term by term (-2/x has an integral where
    the sum has none) and exp of each term: exp(m log(x)) = x**m, which
    integrate needs in later quadratures.

    >>> from sympy import integrate, symbols
    >>> x = symbols("x")
    >>> _exp_integral(2 / x + 1, x, integrate)
    x**2*exp(x)
    """
    terms = Add.make_args(expand(simplify(f)))
    exponent = expand(Add(*(quadrature(term, x) for term in terms)))
    return Mul(*(powdenest(exp(term)) for term in Add.make_args(exponent)))


def abel_first_coefficients(rhs: Expr, w: Symbol) -> tuple[Expr, Expr, Expr, Expr] | None:
    """f3, f2, f1, f0 of an Abel equation of the first kind, rhs = f3 w**3 +
    f2 w**2 + f1 w + f0 with f3 != 0, or None.

    >>> from sympy import symbols
    >>> x, w = symbols("x w")
    >>> abel_first_coefficients(x * w**3 + 1, w)
    (x, 0, 0, 1)
    """
    try:
        polynomial = Poly(expand(rhs), w)
    except PolynomialError:
        return None
    if polynomial.degree() != 3:
        return None
    f3, f2, f1, f0 = polynomial.all_coeffs()
    return f3, f2, f1, f0


def abel_second_coefficients(rhs: Expr, w: Symbol) -> tuple[Expr, Expr, Expr, Expr] | None:
    """g, f2, f1, f0 of an Abel equation of the second kind, rhs = (f2 w**2 +
    f1 w + f0)/(w + g), or None.

    >>> from sympy import symbols
    >>> x, w = symbols("x w")
    >>> abel_second_coefficients((w + x) / w, w)
    (0, 0, 1, x)
    """
    numerator, denominator = fraction(together(rhs))
    try:
        top, bottom = Poly(expand(numerator), w), Poly(expand(denominator), w)
    except PolynomialError:
        return None
    if bottom.degree() != 1 or top.degree() > 2:
        return None
    d1, d0 = bottom.all_coeffs()
    f2, f1, f0 = ([S.Zero] * 3 + [c / d1 for c in top.all_coeffs()])[-3:]
    return d0 / d1, f2, f1, f0


def _cubic_integral(v: Symbol, phi: Expr) -> Expr:
    """int dv/(v**3 + phi), phi a constant.

    >>> from sympy import symbols
    >>> v = symbols("v")
    >>> _cubic_integral(v, S.Zero)
    -1/(2*v**2)
    >>> e = _cubic_integral(v, S(8))
    >>> simplify(e.diff(v) - 1 / (v**3 + 8))
    0
    """
    if phi == 0:
        return -1 / (2 * v**2)
    c = phi ** Rational(1, 3)
    return (
        2 * log(v + c) - log(v**2 - c * v + c**2) + 2 * sqrt(3) * atan((2 * v - c) / (sqrt(3) * c))
    ) / (6 * c**2)


def _homogeneous_integral(v: Symbol, k: Expr) -> Expr:
    """int v dv/(k + v - v**2), k a constant.

    >>> from sympy import symbols
    >>> v = symbols("v")
    >>> all(
    ...     simplify(_homogeneous_integral(v, k).diff(v) - v / (k + v - v**2)) == 0
    ...     for k in (S(2), -S(1) / 4)
    ... )
    True
    """
    if _vanishes([4 * k, S.One]):
        r = S.Half
        return -log(v - r) + r / (v - r)
    root = sqrt(1 + 4 * k)
    r1, r2 = (1 + root) / 2, (1 - root) / 2
    return -(r1 * log(v - r1) - r2 * log(v - r2)) / root


def _constant_value(e: Expr, x: Symbol) -> Expr | None:
    """e, which is to be constant in x, in closed form; None if it is not
    constant or no closed form is found."""
    if e.has(Integral):
        return None
    t = Dummy("x", positive=True)
    et = e.subs(x, t)
    if not _independent(et, t):
        return None
    return _value(et, t)


def abel_first_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr, Expr, Expr],
    x: Symbol,
    y: Expr,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y' = f3 y**3 + f2 y**2 + f1 y + f0 if its
    invariant is constant (handbook 1.4.1, 0.1.4-4), else None: y = u z - s
    with s = f2/(3 f3), u = exp(int (f1 - f2**2/(3 f3)) dx) and xi = int f3
    u**2 dx give the canonical form z' = z**3 + Phi, Phi = (f0 - f1 s + f2 s**2
    - f3 s**3 + s')/(f3 u**3); for Phi constant it separates.

    >>> from sympy import Function, integrate, symbols
    >>> x, c = symbols("x C1")
    >>> y = Function("y")(x)
    >>> abel_first_solution((S.One, S.Zero, S.Zero, S.Zero), x, y, c, integrate)
    Eq(-1/(2*y(x)**2), C1 + x)
    """
    f3, f2, f1, f0 = coefficients
    s = f2 / (3 * f3)
    a = f1 - f2**2 / (3 * f3)
    c0 = f0 - f1 * s + f2 * s**2 - f3 * s**3 + s.diff(x)
    phi: Expr | None = S.Zero
    if not _vanishes([c0]):
        # Phi' = 0 without u
        if not _vanishes([c0.diff(x) * f3, -c0 * f3.diff(x), -3 * c0 * f3 * a]):
            return None
        phi = None
    u = _exp_integral(a, x, quadrature)
    if phi is None and (phi := _constant_value(simplify(c0 / (f3 * u**3)), x)) is None:
        return None
    v = Dummy("v")
    xi = quadrature(simplify(f3 * u**2), x)
    return Eq(_cubic_integral(v, phi).subs(v, (y + s) / u), xi + constant)


def abel_second_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr, Expr, Expr],
    x: Symbol,
    y: Expr,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of (y + g) y' = f2 y**2 + f1 y + f0 if its
    invariant is constant or linear (handbook 1.3, 0.1.4-5), else None: z = y +
    g gives z z' = f2 z**2 + F1 z + F0, F1 = f1 - 2 f2 g + g', F0 = f2 g**2 -
    f1 g + f0. For F1 = 0 it is linear in z**2. Else z = E w, E = exp(int f2
    dx), and xi = int F1/E dx give the canonical form w w' - w = Phi, Phi =
    F0/(E F1). It separates if Phi is constant, and is homogeneous if Phi is
    linear in xi: dPhi/dxi = F0 (F0'/F0 - f2 - F1'/F1)/F1**2 = k constant,
    xi = Phi/k.

    >>> from sympy import Function, integrate, symbols
    >>> x, c = symbols("x C1")
    >>> y = Function("y")(x)
    >>> abel_second_solution((S.Zero, S.Zero, S.One, S.One), x, y, c, integrate)
    Eq(y(x) - log(y(x) + 1), C1 + x)
    """
    g, f2, f1, f0 = coefficients
    F1 = f1 - 2 * f2 * g + g.diff(x)
    F0 = f2 * g**2 - f1 * g + f0
    z = y + g
    if _vanishes([F1]):
        E2 = _exp_integral(2 * f2, x, quadrature)
        return Eq(z**2, E2 * (constant + quadrature(simplify(2 * F0 / E2), x)))
    k = _constant_value((F0.diff(x) - F0 * f2 - F0 * F1.diff(x) / F1) / F1**2, x)
    if k is None:
        return None
    E = _exp_integral(f2, x, quadrature)
    v = Dummy("v")
    if k == 0:
        phi = S.Zero if _vanishes([F0]) else _constant_value(simplify(F0 / (E * F1)), x)
        if phi is None:
            return None
        xi = quadrature(simplify(F1 / E), x)
        if phi == 0:
            return Eq(y, E * (xi + constant) - g)
        return Eq(z / E - phi * log(z / E + phi), xi + constant)
    xi = simplify(F0 / (k * E * F1))
    return Eq(_homogeneous_integral(v, k).subs(v, z / (E * xi)) - log(xi), constant)
