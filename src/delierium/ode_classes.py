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

Generalized Emden-Fowler equations y'' = A x**n y**m y'**l (handbook 2.3,
2.5.2) by discrete transformations: the swap x <-> y, x = 1/t with y = w/t
(l = 0) and the Bäcklund transformation of order 3 (Zaitsev, Polyanin;
X = y'**(1 - l), Y = x**(n + 1)) map the class to itself. A chain of them
to an autonomous or y-free equation, which integrate_ode solves, gives the
solutions as parametric curves. These transformations are no Lie symmetries:
the Bäcklund transformation is not a point transformation.

Linear equations y'' + P y' + Q y = R (handbook 0.2, 2.1): w = y'/y turns
the homogeneous equation into the Riccati equation w' = -w**2 - P w - Q;
its particular solution w0 gives y1 = exp(int w0 dx), reduction of order
y2 = y1 int E/y1**2 dx with E = exp(-int P dx), and variation of
parameters the particular solution for R. Order n > 2: an exponential
solution y1 = exp(int w dx), w = k b with b from the coefficients as for
Riccati equations, and y = y1 u turns the equation into a linear one of
order n - 1 in u' (reduction of order), solved the same way.
"""

import random
from collections.abc import Callable, Sequence

import mpmath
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
    binomial,
    cancel,
    exp,
    expand,
    fraction,
    lambdify,
    log,
    powdenest,
    powsimp,
    roots,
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


type EmdenFowler = tuple[Expr, Expr, Expr, Expr]
type Curve = tuple[Symbol, Expr, Expr]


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
    factor, monomial = powsimp(rhs).as_independent(x, w0, w1, as_Add=False)
    powers = monomial.as_powers_dict()
    if set(powers) - {x, w0, w1} or any(e.has(x, w0, w1) for e in powers.values()):
        return None
    return factor, powers.get(x, S.Zero), powers.get(w0, S.Zero), powers.get(w1, S.Zero)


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


def emden_fowler_path(p: EmdenFowler, depth: int = 8) -> list[tuple[str, EmdenFowler]] | None:
    """The shortest chain of discrete transformations (handbook 2.3, 2.5.2:
    the swap x <-> y, x = 1/t with y = w/t, and the Bäcklund transformation of
    order 3) from y'' = A x**n y**m y'**l to an autonomous (n = 0) or
    y-free (m = 0) equation: the steps with the parameters before each step.
    None if the equation is one already, or no chain of at most depth steps
    reaches one.

    >>> from sympy import symbols
    >>> A = symbols("A")
    >>> [s for s, _ in emden_fowler_path((A, S(1), Rational(-5, 3), S.Zero))]
    ['B', 'B', 'P']
    """

    def simple(q: EmdenFowler) -> bool:
        return q[1] == 0 or q[2] == 0

    if simple(p):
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
                if simple(r):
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


def curve_satisfies(ode: Expr, curve: Curve, x: Symbol, y: Expr, order: int) -> bool:
    """Whether the curve (parameter, x, y) satisfies ode = 0 (in x and the
    function y) at random points: the derivatives of y as quotients of
    derivatives by the parameter, antiderivatives (Integral) as free values.
    True if it vanishes at two of twenty points: the fractional powers of a
    back transformation hold on one branch, y = s**2 solves an equation in
    sqrt(y) = s only where s > 0, and a wrong curve vanishes at none.

    >>> from sympy import Function, symbols
    >>> X = symbols("X")
    >>> y = Function("y")(X)
    >>> t = symbols("t")
    >>> curve_satisfies(y.diff(X, 2) - 2, (t, t, t**2), X, y, 2)
    True
    >>> curve_satisfies(y.diff(X, 2) + 2, (t, t, t**2), X, y, 2)
    False
    """
    p, X, Y = curve
    derivatives = [Y]
    for _ in range(order):
        derivatives.append(derivatives[-1].diff(p) / X.diff(p))
    e = ode.xreplace({y.diff(x, k): derivatives[k] for k in range(1, order + 1)})
    e = e.xreplace({y: Y}).xreplace({x: X})
    e = e.xreplace({i: Dummy("J") for i in e.atoms(Integral)})
    variables = sorted(e.free_symbols, key=str)
    # lambdify: evalf on the large expressions of several Bäcklund steps is slow
    f = lambdify(variables, e, modules="mpmath")
    rng = random.Random(1)
    hits = 0
    with mpmath.workdps(30):
        for _ in range(20):
            point = [mpmath.mpf(rng.randint(31, 169)) / 100 for _ in variables]
            try:
                value = complex(f(*point))
            except (ZeroDivisionError, ValueError, TypeError, OverflowError):
                continue
            if numerically_zero(value, 1):
                hits += 1
                if hits == 2:
                    return True
    return False


def linear_second_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr, Expr],
    x: Symbol,
    y: Expr,
    constants: tuple[Symbol, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y'' + P y' + Q y = R (handbook 2.1) by a
    particular solution w0 of the Riccati equation w' = -w**2 - P w - Q of
    w = y'/y (riccati_particular), else None: y1 = exp(int w0 dx), y2 = y1
    int E/y1**2 dx with E = exp(-int P dx) (reduction of order, E is the
    Wronskian), and for R != 0 variation of the constants.

    >>> from sympy import Function, integrate, symbols
    >>> x, c1, c2 = symbols("x C1 C2")
    >>> y = Function("y")(x)
    >>> linear_second_solution((-2 / x, 2 / x**2, S.Zero), x, y, (c1, c2), integrate)
    Eq(y(x), C1*x + C2*x**2)
    """
    P, Q, R = coefficients
    w0 = riccati_particular(-S.One, -P, -Q, x)
    if w0 is None:
        return None
    y1 = _exp_integral(w0, x, quadrature)
    E = _exp_integral(-P, x, quadrature)
    y2 = y1 * quadrature(simplify(E / y1**2), x)
    c1, c2 = constants
    solution = c1 * y1 + c2 * y2
    if R != 0:
        solution += y2 * quadrature(simplify(y1 * R / E), x) - y1 * quadrature(
            simplify(y2 * R / E), x
        )
    return Eq(y, solution)


def linear_coefficients(rhs: Expr, w: Sequence[Symbol]) -> tuple[list[Expr], Expr] | None:
    """a_0 ... a_(n-1) and R of a linear equation y^(n) + sum a_k y^(k) = R,
    y^(n) = rhs in the jet symbols w = (y, y', ..., y^(n-1)), or None if rhs
    is not linear in them.

    >>> from sympy import symbols
    >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
    >>> linear_coefficients(-x * w2 + w0 + 1, [w0, w1, w2])
    ([-1, 0, x], 1)
    """
    try:
        polynomial = Poly(expand(rhs), *w)
    except PolynomialError:
        return None
    if polynomial.total_degree() > 1:
        return None
    return [-polynomial.coeff_monomial(v) for v in w], polynomial.coeff_monomial(1)


def _logarithmic_derivatives(w: Expr, n: int, t: Symbol) -> list[Expr]:
    """y^(k)/y for k = 0 ... n, y = exp(int w dt): B_0 = 1, B_(k+1) = B_k' +
    w B_k.

    >>> from sympy import symbols
    >>> t, k = symbols("t k")
    >>> _logarithmic_derivatives(k, 2, t)
    [1, k, k**2]
    """
    result = [S.One]
    for _ in range(n):
        result.append(expand(result[-1].diff(t) + w * result[-1]))
    return result


def _linear_bases(a: Sequence[Expr], t: Symbol) -> list[Expr]:
    """The functions b of the ansatz w = k b: 1, t, 1/t, the terms of the
    coefficients and of their ratios and their reciprocals, simplest first."""
    found = {S.One, t, 1 / t}
    sources = list(a) + [a[k] / a[k + 1] for k in range(len(a) - 1) if a[k + 1] != 0]
    for source in sources:
        for term in Add.make_args(expand(powsimp(source))):
            _, b = term.as_independent(t, as_Add=False)
            if b.has(t):
                found |= {b, 1 / b}
    return sorted(found, key=lambda b: (b.count_ops(), str(b)))


def _common_roots(e: Expr, k: Symbol, t: Symbol) -> list[Expr]:
    """Candidates for the constants k with e(k, t) = 0 for all t: the roots
    of the k-polynomial at the t-dependent factor of lowest degree in k of
    the numerator of e (each such factor must vanish)."""
    numerator = expand(together(e).as_numer_denom()[0])
    groups: dict[Expr, Expr] = {}
    for term in Add.make_args(numerator):
        c, phi = term.as_independent(t, as_Add=False)
        groups[phi] = groups.get(phi, S.Zero) + c
    polynomials = []
    for g in groups.values():
        if g == 0:
            continue
        if not g.has(k):
            return []
        try:
            polynomials.append(Poly(g, k))
        except PolynomialError:
            continue
    if not polynomials:
        return []
    return list(roots(min(polynomials, key=lambda p: p.degree())))


def exponential_solution(a: Sequence[Expr], x: Symbol) -> Expr | None:
    """w with y = exp(int w dx) a solution of y^(n) + sum a_k y^(k) = 0, w =
    k b (see the module), or None.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> exponential_solution([-2 / x**3, 2 / x**2, -2 / x], x)
    1/x
    """
    n = len(a)
    t = Dummy("x", positive=True)
    k = Dummy("k")
    coefficients = [c.subs(x, t) for c in a]
    for b in _linear_bases(coefficients, t):
        B = _logarithmic_derivatives(k * b, n, t)
        residual = B[n] + Add(*(c * B[j] for j, c in enumerate(coefficients)))
        for root in _common_roots(residual, k, t):
            if (root != 0 or b == 1) and _vanishes([residual.subs(k, root)]):
                return simplify(root * b.subs(t, x))
    return None


def _reduced_order(a: Sequence[Expr], w: Expr, x: Symbol) -> list[Expr]:
    """The coefficients of the equation in v = u' for y = y1 u, y1 = exp(int w
    dx) a solution: v^(n-1) + sum c_i v^(i-1) = R/y1, c_i = sum_(j >= i)
    a_j binomial(j, i) B_(j-i).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _reduced_order([S.Zero, S.Zero], S.Zero, x)
    [0]
    """
    n = len(a)
    full = [*a, S.One]
    B = _logarithmic_derivatives(w, n, x)
    return [
        cancel(Add(*(full[j] * binomial(j, i) * B[j - i] for j in range(i, n + 1))))
        for i in range(1, n)
    ]


def linear_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    a: Sequence[Expr],
    R: Expr,
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y^(n) + sum a_k y^(k) = R by exponential
    solutions and reduction of order (see the module), else None; constants
    C1 ... Cn.

    >>> from sympy import Function, integrate, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> c = symbols("C1:4")
    >>> linear_solution([S.Zero, S.Zero, S.Zero], S.Zero, x, y, c, integrate)
    Eq(y(x), C1*x + C2*x**2/2 + C3)
    """
    n = len(a)
    if n == 1:
        E = _exp_integral(-a[0], x, quadrature)
        return Eq(y, E * (constants[0] + quadrature(simplify(R / E), x)))
    if n == 2:
        return linear_second_solution((a[1], a[0], R), x, y, tuple(constants[:2]), quadrature)
    w = exponential_solution(a, x)
    if w is None:
        return None
    y1 = _exp_integral(w, x, quadrature)
    reduced = linear_solution(
        _reduced_order(a, w, x), simplify(R / y1), x, y, constants[: n - 1], quadrature
    )
    if reduced is None:
        return None
    v = expand(reduced.rhs)
    parts = [v.coeff(c) for c in constants[: n - 1]]
    rest = v - Add(*(c * p for c, p in zip(constants[: n - 1], parts, strict=True)))
    integral = Add(*(c * quadrature(p, x) for c, p in zip(constants[: n - 1], parts, strict=True)))
    if rest != 0:
        integral += quadrature(rest, x)
    return Eq(y, y1 * (constants[n - 1] + integral))
