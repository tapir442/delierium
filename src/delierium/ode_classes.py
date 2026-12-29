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
linear follows from the coefficients without a quadrature. Other Phi: the handbook's
table of solvable canonical forms (abel_table), the parameters of an entry
from the coefficients, its parametric solution mapped back; xi is also
shifted by a constant (its integration constant is free). First kind
otherwise: a particular solution r and y = r + 1/w give the second kind.
Second kind z z' = F1 z + c with c constant and int F1 in exp(+-k x):
x as a function of z - int F1 dx, exp(k x) solves a Riccati equation.

Other first-order equations y' = M/N (handbook 0.1.3-4, 1.4.2-5) by an
integrating factor mu(z) of M dx - N dy, z = x, y, x -+ y, x**2 -+ y**2, x
y or y/x: the potential F(x, y) = C1 by two quadratures. M and N
polynomials (handbook 1.4.2-5): x as a function of u = y - k x - c, an
invariant line (or of y), is often a Riccati or Abel equation or exact.

Generalized Emden-Fowler equations y'' = A x**n y**m y'**l (handbook 2.3,
2.5.2) by discrete transformations: the swap x <-> y, x = 1/t with y = w/t
(l = 0) and the Bäcklund transformation of order 3 (Zaitsev, Polyanin;
X = y'**(1 - l), Y = x**(n + 1)) map the class to itself. A chain of them
to an autonomous or y-free equation, which integrate_ode solves, gives the
solutions as parametric curves. These transformations are no Lie symmetries:
the Bäcklund transformation is not a point transformation.

Linear equations y'' + P y' + Q y = R (handbook 0.2, 2.1): w = y'/y turns
the homogeneous equation into the Riccati equation w' = -w**2 - P w - Q;
its particular solution w0 (first one free of a function K in the
coefficients, w = -Q_j/P_j by the powers of K, handbook 2.1.9) gives
y1 = exp(int w0 dx), reduction of order
y2 = y1 int E/y1**2 dx with E = exp(-int P dx), and variation of
parameters the particular solution for R. Without w0 (R = 0): the normal
form u'' + I u = 0, y = exp(-int P/2 dx) u, I = Q - P**2/4 - P'/2, in
Bessel or Whittaker functions of z = alpha x**k or beta exp(l x) (handbook
2.1.2, 2.1.3). Or with three regular singular points: Gauss's 2F1
by Riemann's P-symbol (equal exponents, Legendre: s = (x - m)**2 about the
midpoint m, or at infinity). Coefficients in trigonometric or hyperbolic
functions of one argument u = c x (handbook 2.1.4, 2.1.6): t = sin u, cos
u, tan u (sinh u, cosh u, tanh u, exp u, exp 2u) as the new independent
variable makes them rational in t, solved as above. Last, A + B cos(2 c x)
(sin, cosh) in the normal form: Mathieu functions. Order n > 2: an exponential
solution y1 = exp(int w dx), w = k b with b from the coefficients as for
Riccati equations, and y = y1 u turns the equation into a linear one of
order n - 1 in u' (reduction of order), solved the same way. With
coefficients rational in x the exponential solutions are complete: the
first-order right factors of the operator (linear_operators, #23); an
operator of order 3 without them may have a right factor of order 2.
"""

import random
from collections.abc import Callable, Iterable, Iterator, Sequence
from functools import cache, partial
from itertools import combinations, permutations

import mpmath
from mpmath.libmp import NoConvergence
from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Matrix,
    Mul,
    Poly,
    PolynomialError,
    Pow,
    Rational,
    S,
    Symbol,
    Wild,
    acos,
    acosh,
    acot,
    acoth,
    asin,
    asinh,
    atan,
    atanh,
    besselj,
    bessely,
    binomial,
    cancel,
    cos,
    cosh,
    cot,
    coth,
    exp,
    exp_polar,
    expand,
    expand_func,
    expand_power_base,
    expand_trig,
    factor_list,
    factor_terms,
    factorial,
    ff,
    flatten,
    fraction,
    hyper,
    ilcm,
    lambdify,
    limit,
    linear_eq_to_matrix,
    log,
    mathieuc,
    mathieus,
    meijerg,
    powdenest,
    powsimp,
    preorder_traversal,
    rf,
    roots,
    simplify,
    sin,
    sinh,
    solve,
    sqrt,
    symbols,
    tan,
    tanh,
    together,
)
from sympy import factor as factorized
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import (
    InverseTrigonometricFunction,
    TrigonometricFunction,
)

from delierium import abel_table as table
from delierium.abel_table import TABLE
from delierium.antiderivatives import elementary_integral
from delierium.helpers import numerically_zero
from delierium.hyperexponential import parametric_denominator, rational_integral
from delierium.kernel_factors import (
    _may_have_common_root,
    _normal,
    _vanishes,
    circular_solutions,
    kernel_factor,
    kernel_left_factor,
    kernel_particular,
)
from delierium.linear_operators import LinearOperator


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
    # _normal: a**2 atan(x)**2 also where R has the factor x**2 + 1 (2.1.7.58)
    for term in {*Add.make_args(expand(R / P)), *Add.make_args(expand(_normal(R / P, x)))}:
        _, b = term.as_independent(x, as_Add=False)
        if b.has(x):
            found.add(_half_power(b))
    # y = g(x), an undefined function (handbook 2.1.9.83)
    functions = Add(P, Q, R).atoms(AppliedUndef)
    found.update(g.diff(x) / g for g in functions if g.has(x))
    # y = c(x) for c y'' = c'' y (2.1.3.78, 2.1.5.8, 2.1.5.9)
    c = fraction(together(R / P))[1]
    found.update(d.diff(x) / d for d in Mul.make_args(c) if not d.is_rational_function(x))
    return sorted(found, key=lambda b: (b.count_ops(), str(b)))


def _half_power(b: Expr) -> Expr:
    """sqrt(b) of a product factor by factor, sqrt(log(x)**2) = log(x).

    >>> from sympy import log, symbols
    >>> x, n = symbols("x n")
    >>> _half_power(x ** (2 * n) * log(x) ** 2)
    x**n*log(x)
    """
    powers = (f.as_base_exp() for f in Mul.make_args(b))
    return Mul(*(base ** (exponent / 2) for base, exponent in powers))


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
    # numerically first: the closed form of a large root is slow (PZ 3.1.9.15)
    if not _independent(root, t) or not _vanishes([root**2, beta * root, gamma]):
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

    Else y0 = -Q/P - z, z = k b a solution of z' = -P z**2 - Q z - R - (Q/P)'
    (handbook 2.1.2.17).

    >>> riccati_particular(S.One, a, -a * x**n - x ** (2 * n) - n * x ** (n - 1), x)
    -a - x**n
    """
    y0 = _riccati_monomial(P, Q, R, x)
    if y0 is not None or Q == 0:
        return y0
    shift = _normal(cancel(Q / P), x)
    # factor: b = 1/(k + exp(x)), not the root of an expanded square (2.1.3.42)
    z = _riccati_monomial(-P, -Q, factorized(_normal(-R - shift.diff(x), x)), x)
    if z is None:
        return None
    y0 = -shift - z
    return y0 if _vanishes([y0.diff(x), -P * y0**2, -Q * y0, -R]) else None


def _riccati_monomial(P: Expr, Q: Expr, R: Expr, x: Symbol) -> Expr | None:
    """The solution y0 = k b of riccati_particular, or None.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _riccati_monomial(S.One, S.Zero, -2 / x**2, x)
    -2/x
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
    return Eq(y, y0 + mu / (constant - quadrature(_simplified(P * mu), x)))


def _simplified(e: Expr) -> Expr:
    """simplify, an unevaluated integral in e (quadrature) as an unknown
    function: evaluated, split or rewritten it may differ by a constant from
    the same integral elsewhere in the solution (PZ 1.2.3.39, 3.1.8.73).

    >>> from sympy import Integral, symbols
    >>> x, t = symbols("x t")
    >>> _simplified((x**2 + x) / x * Integral(t, (t, x)))
    (x + 1)*Integral(t, (t, x))
    >>> _simplified(Integral(t, (t, x)) + Integral(t**2, (t, x)))
    Integral(t, (t, x)) + Integral(t**2, (t, x))
    """
    # functions of one name are equal: one name for each integral
    inner = {
        # pylint: disable-next=not-callable
        integral: Function(f"_J{k}")(*sorted(integral.free_symbols, key=str))
        for k, integral in enumerate(sorted(e.atoms(Integral), key=str))
    }
    if not inner:
        return simplify(e)
    # xreplace takes the outer one of nested integrals
    kept = e.xreplace(inner)
    return simplify(kept).xreplace({f: integral for integral, f in inner.items()})


def _exp_integral(f: Expr, x: Symbol, quadrature: Callable[[Expr, Symbol], Expr]) -> Expr:
    """exp(int f dx), the integral term by term (-2/x has an integral where
    the sum has none) and exp of each term: exp(m log(x)) = x**m, which
    integrate needs in later quadratures.

    >>> from sympy import integrate, symbols
    >>> x = symbols("x")
    >>> _exp_integral(2 / x + 1, x, integrate)
    x**2*exp(x)
    """
    if f.is_rational_function(x) and parametric_denominator(f, x):
        F = rational_integral(f, x)
        if F is not None:
            return Mul(*(powdenest(exp(term)) for term in Add.make_args(F)))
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
    xi = quadrature(_simplified(f3 * u**2), x)
    return Eq(_cubic_integral(v, phi).subs(v, (y + s) / u), xi + constant)


def _abel_bases(coefficients: tuple[Expr, Expr, Expr, Expr], x: Symbol) -> list[Expr]:
    """The functions b of the ansatz r = k b for abel_first_particular,
    simplest first: the x-factors of the terms of f2/f3, f1/f2, f0/f1 and
    their square and cube roots in f1/f3 and f0/f3."""
    f3, f2, f1, f0 = coefficients
    sources = [(f2 / f3, 1), (f1 / f3, 2), (f0 / f3, 3)]
    sources += [(c / d, 1) for c, d in ((f1, f2), (f0, f1)) if d != 0]
    found = {S.One, x, 1 / x}
    for source, root in sources:
        for term in Add.make_args(expand(powsimp(source))):
            _, b = term.as_independent(x, as_Add=False)
            if b.has(x):
                found.add(powdenest(b ** Rational(1, root), force=True))
    return sorted(found, key=lambda b: (b.count_ops(), str(b)))


def abel_first_particular(coefficients: tuple[Expr, Expr, Expr, Expr], x: Symbol) -> Expr | None:
    """A solution r = k b of y' = f3 y**3 + f2 y**2 + f1 y + f0, 0 for f0 =
    0, else None: b from the coefficients as for Riccati equations (terms of
    f2/f3, square roots of f1/f3, cube roots of f0/f3 and so on), k a common
    root of the residual (handbook 1.4.1).

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> abel_first_particular((-S.One, S.Zero, 3 * a**2 * x**2, a - 2 * a**3 * x**3), x)
    a*x
    """
    f3, f2, f1, f0 = coefficients
    if f0 == 0:
        return S.Zero
    k = Dummy("k")
    for b in _abel_bases(coefficients, x):
        residual = f3 * k**3 * b**3 + f2 * k**2 * b**2 + f1 * k * b + f0 - k * b.diff(x)
        for root in _common_roots(residual, k, x):
            r = simplify(root * b)
            if root != 0 and _vanishes([r.diff(x), -f3 * r**3, -f2 * r**2, -f1 * r, -f0]):
                return r
    return None


def abel_first_to_second(
    coefficients: tuple[Expr, Expr, Expr, Expr], r: Expr
) -> tuple[Expr, Expr, Expr, Expr]:
    """For a solution r of y' = f3 y**3 + f2 y**2 + f1 y + f0: y = r + 1/w
    gives the Abel equation of the second kind w w' = -G1 w**2 - G2 w - f3,
    G2 = 3 f3 r + f2, G1 = 3 f3 r**2 + 2 f2 r + f1; its coefficients (g, f2,
    f1, f0) as abel_second_coefficients gives them.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> abel_first_to_second((-S.One, S.Zero, 3 * a**2 * x**2, a - 2 * a**3 * x**3), a * x)
    (0, 0, 3*a*x, 1)
    """
    f3, f2, f1, _ = coefficients
    G2 = 3 * f3 * r + f2
    G1 = 3 * f3 * r**2 + 2 * f2 * r + f1
    return S.Zero, cancel(-G1), cancel(-G2), cancel(-f3)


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
        return Eq(z**2, E2 * (constant + quadrature(_simplified(2 * F0 / E2), x)))
    k = _constant_value((F0.diff(x) - F0 * f2 - F0 * F1.diff(x) / F1) / F1**2, x)
    if k is None:
        return None
    E = _exp_integral(f2, x, quadrature)
    v = Dummy("v")
    if k == 0:
        phi = S.Zero if _vanishes([F0]) else _constant_value(_simplified(F0 / (E * F1)), x)
        if phi is None:
            return None
        xi = quadrature(_simplified(F1 / E), x)
        if phi == 0:
            return Eq(y, E * (xi + constant) - g)
        return Eq(z / E - phi * log(z / E + phi), xi + constant)
    xi = _simplified(F0 / (k * E * F1))
    return Eq(_homogeneous_integral(v, k).subs(v, z / (E * xi)) - log(xi), constant)


def _factor_variables(x: Symbol, y: Symbol, t: Symbol) -> list[tuple[Expr, Expr, Expr]]:
    """The variables z of integrating factors mu(z), each with y and x at a
    point where z = t."""
    return [
        (x, y, t),
        (y, t, x),
        (x - y, -t, 0),
        (x + y, t, 0),
        (x**2 - y**2, sqrt(-t), 0),
        (x**2 + y**2, sqrt(t), 0),
        (x * y, t, 1),
        (y / x, t, 1),
    ]


def integrating_factor(
    P: Expr, Q: Expr, x: Symbol, y: Symbol, quadrature: Callable[[Expr, Symbol], Expr]
) -> tuple[Expr, Expr] | None:
    """mu and z with mu(z) (P dx + Q dy) exact, z one of x, y, x -+ y, x**2
    -+ y**2, x y or y/x (handbook 0.1.3-4); None if there is none of these.
    mu(z) exists if R = (P_y - Q_x)/(Q z_x - P z_y) depends on z only, then
    mu = exp(int R dz).

    >>> from sympy import integrate, symbols
    >>> x, y = symbols("x y")
    >>> integrating_factor(y**2 - x**2 + x, y**2 - x**2 + y, x, y, integrate)
    (1/(2*x - 2*y - 1), x - y)
    """
    r = cancel(P.diff(y) - Q.diff(x))
    if r == 0:
        return S.One, x
    t = Dummy("t")
    for z, y_at, x_at in _factor_variables(x, y, t):
        den = cancel(Q * z.diff(x) - P * z.diff(y))
        if den == 0:
            continue
        R = cancel(r / den)
        if cancel(R.diff(x) * z.diff(y) - R.diff(y) * z.diff(x)) != 0:
            continue
        Rt = cancel(R.subs({x: x_at, y: y_at}, simultaneous=True))
        if Rt.has(x, y, S.NaN, S.ComplexInfinity):
            continue
        return powdenest(_exp_integral(Rt, t, quadrature).subs(t, z), force=True), z
    return None


def _x_integral(
    f: Expr, z: Expr, names: tuple[Symbol, Symbol], quadrature: Callable[[Expr, Symbol], Expr]
) -> Expr:
    """int f dx at fixed y, in z instead of x where z is x -+ y, x y or y/x
    (x = u + y, ...: integrate finds exp(a/(x - y)) terms only in u)."""
    x, y = names
    u = Dummy("u")
    inverse = {x - y: u + y, x + y: u - y, x * y: u / y, y / x: y / u}.get(z)
    if inverse is None:
        return quadrature(f, x)
    integrand = cancel(f.subs(x, inverse) * inverse.diff(u))
    return quadrature(integrand, u).subs(u, z)


def exact_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    rhs: Expr,
    x: Symbol,
    w: Symbol,
    y: Expr,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of w' = rhs = M/N, written M dx - N dw = 0, by an
    integrating factor mu (integrating_factor): the potential F of mu (M dx
    - N dw), F(x, y) = C1, integrated in x at fixed w (in z where mu is a
    function of z = x -+ w, x w or w/x, else or then in x); None without mu
    or if the dw part of F depends on x.

    >>> from sympy import Function, integrate, symbols
    >>> x, w, c = symbols("x w C1")
    >>> y = Function("y")(x)
    >>> exact_solution(-2 * x * w / (w**2 + x**2), x, w, y, c, integrate)
    Eq(-x**2*y(x) - y(x)**3/3, C1)
    """
    M, N = fraction(cancel(rhs))
    if not N.has(w) and not M.has(w):
        return None
    factor = integrating_factor(M, -N, x, w, quadrature)
    if factor is None or factor[0].has(Integral):
        # mu as an integral: the potential is a double integral that integrate cannot do
        return None
    mu, z = factor
    # in z first; its antiderivative may hold Ei and expint on another branch
    for variable in dict.fromkeys([z, x]):
        F = _x_integral(cancel(mu * M), variable, (x, w), quadrature)
        rest = cancel(-mu * N - F.diff(w))
        # an integral in x (with x in its limits) cannot be tested at points
        if not rest.has(x) or (not rest.has(Integral) and _independent(rest, x)):
            F += quadrature(rest.subs(x, 1) if rest.has(x) else rest, w)
            return Eq(F.subs(w, y), constant)
    return None


def invariant_lines(M: Expr, N: Expr, x: Symbol, w: Symbol) -> list[Expr] | None:
    """The invariant lines w - k x - c (k, c constants) of x' = N, w' = M:
    M - k N vanishes on them. None unless M and N are polynomials in x and w
    of degree 3 at most (solve stays cheap).

    >>> from sympy import symbols
    >>> x, w = symbols("x w")
    >>> invariant_lines(w**2 - x**2, w**2 - x**2 + x + w, x, w)
    [w + x]
    """
    try:
        degree = max(Poly(M, x, w).total_degree(), Poly(N, x, w).total_degree())
    except PolynomialError:
        return None
    if degree > 3:
        return None
    k, c = Dummy("k"), Dummy("c")
    e = expand((M - k * N).subs(w, k * x + c))
    if e == 0:
        return []
    lines = []
    for s in solve(Poly(e, x).coeffs(), [k, c], dict=True):
        if set(s) == {k, c} and not any(v.has(k, c) for v in s.values()):
            lines.append(w - s[k] * x - s[c])
    return lines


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
    w0: Expr | None = None,
) -> Eq | None:
    """The general solution of y'' + P y' + Q y = R (handbook 2.1) by a
    particular solution w0 of the Riccati equation w' = -w**2 - P w - Q of
    w = y'/y (riccati_particular, or given), else None: y1 = exp(int w0 dx), y2 = y1
    int E/y1**2 dx with E = exp(-int P dx) (reduction of order, E is the
    Wronskian), and for R != 0 variation of the constants.

    >>> from sympy import Function, integrate, symbols
    >>> x, c1, c2 = symbols("x C1 C2")
    >>> y = Function("y")(x)
    >>> linear_second_solution((-2 / x, 2 / x**2, S.Zero), x, y, (c1, c2), integrate)
    Eq(y(x), C1*x + C2*x**2)
    """
    P, Q, R = coefficients
    if w0 is None:
        w0 = riccati_particular(-S.One, -P, -Q, x)
    if w0 is None:
        return None
    y1 = _exp_integral(w0, x, quadrature)
    E = _exp_integral(-P, x, quadrature)
    r = cancel(-P - 2 * w0)
    if R == 0 and r.is_rational_function(x):
        # E/y1**2 up to a constant factor, without simplify (PZ 2.1.2.205)
        y2 = y1 * quadrature(_exp_integral(r, x, quadrature), x)
    else:
        y2 = y1 * quadrature(_simplified(E / y1**2), x)
    c1, c2 = constants
    solution = c1 * y1 + c2 * y2
    if R != 0:
        solution += y2 * quadrature(_simplified(y1 * R / E), x) - y1 * quadrature(
            _simplified(y2 * R / E), x
        )
    return Eq(y, solution)


_HALF = Rational(1, 2)


def _power_terms(I: Expr, x: Symbol) -> dict[Expr, Expr] | None:
    """{e: c} for I = sum c x**e (c free of x, c != 0), None if a term is of
    another form.

    >>> from sympy import symbols
    >>> x, a, n = symbols("x a n")
    >>> _power_terms(a * x**n + 3 / x**2, x)
    {-2: 3, n: a}
    >>> _power_terms(a * x ** (2 * n) / x**2 + x ** (n - 1), x)
    {2*n - 2: a, n - 1: 1}
    """
    terms: dict[Expr, Expr] = {}
    denested = expand_power_base(powdenest(expand(I), force=True), force=True)
    for term in Add.make_args(expand(denested)):
        # powsimp writes x**(2 n)/x**2 as a power of a product
        powers = [f.as_base_exp() for f in Mul.make_args(term) if f.has(x)]
        if any(base != x or e.has(x) for base, e in powers):
            return None
        e = expand(Add(*(e for _, e in powers)))
        terms[e] = terms.get(e, S.Zero) + term.as_independent(x, as_Add=False)[0]
    return {e: c for e, c in sorted(terms.items(), key=str) if simplify(c) != 0}


def _exponential_terms(I: Expr, x: Symbol) -> dict[Expr, Expr] | None:
    """{l: c} for I = sum c exp(l x) (c and l free of x), None if a term is
    of another form.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _exponential_terms(a * exp(2 * x) + 1, x)
    {0: 1, 2: a}
    """
    terms: dict[Expr, Expr] = {}
    for term in Add.make_args(expand(powsimp(expand(I)))):
        c, slope = S.One, S.Zero
        for factor in Mul.make_args(powsimp(term)):
            if factor.func == exp and factor.has(x):
                slope += cancel(expand(factor.args[0]) / x)
            elif factor.has(x):
                return None
            else:
                c *= factor
        if slope.has(x):
            return None
        terms[slope] = terms.get(slope, S.Zero) + c
    return {e: c for e, c in sorted(terms.items(), key=str) if simplify(c) != 0}


def _shifted(I: Expr, x: Symbol) -> tuple[Expr, Expr]:
    """I in t = x + s and s: for I of degree 1 (a t) or 2 (a t**2 + c) in x,
    or rational with the only pole t = 0; else I and 0.

    >>> from sympy import symbols
    >>> x, a, b = symbols("x a b")
    >>> _shifted(x / (a * x + b), x)
    (1/a - b/(a**2*x), b/a)
    """
    for b in sorted({p.base for p in I.atoms(Pow) if p.exp.free_symbols and p.has(x)}, key=str):
        # (b x + c)**m (handbook 2.1.5.7)
        if (c := b.diff(x)) != 0 and not c.has(x) and (s := cancel(b / c - x)) != 0:
            slope, z = c, Dummy("z")
            J = I.replace(
                lambda p, base=b: p.is_Pow and p.base == base,
                lambda p, new=slope * z: expand_power_base(new**p.exp, force=True),
            )
            return expand(J.subs(x, x - s).subs(z, x)), s
    try:
        polynomial = Poly(I, x)
    except PolynomialError:
        return _shifted_to_pole(I, x)
    coefficients = polynomial.all_coeffs()
    if polynomial.degree() == 1:
        s = coefficients[1] / coefficients[0]
    elif polynomial.degree() == 2:
        s = coefficients[1] / (2 * coefficients[0])
    else:
        return I, S.Zero
    return expand(I.subs(x, x - s)), s


def _shifted_to_pole(I: Expr, x: Symbol) -> tuple[Expr, Expr]:
    """_shifted for a rational I with one pole x = -s, else I and 0."""
    if not I.is_rational_function(x):
        return I, S.Zero
    factors = [q for q, _ in factor_list(fraction(cancel(I))[1])[1] if q.has(x)]
    if len(factors) != 1 or (q := Poly(factors[0], x)).degree() != 1:
        return I, S.Zero
    s = cancel(q.eval(0) / q.LC())
    return expand(cancel(I.subs(x, x - s))), s


def _bessel(nu: Expr, z: Expr) -> list[Expr]:
    """J_nu(z), Y_nu(z): sqrt(z) Z_nu(z) solves W'' + (1 - (nu**2 - 1/4)/z**2) W
    = 0."""
    return [besselj(nu, z), bessely(nu, z)]


def _whittaker(kappa: Expr, mu: Expr, z: Expr) -> list[Expr] | None:
    """Whittaker's M_(kappa, mu), M_(kappa, -mu): W'' + (-1/4 + kappa/z + (1/4
    - mu**2)/z**2) W = 0. For 2 mu an integer M_(kappa, mu) and W_(kappa, mu)
    (Kummer's U as a Meijer G function), or W_(-kappa, mu)(-z) where that
    one is a multiple of M (1/2 + mu - kappa an integer <= 0); None if
    neither is independent of M."""
    zeta = Dummy("zeta")
    M = [
        exp(-zeta / 2) * zeta ** (_HALF + m) * hyper([_HALF + m - kappa], [1 + 2 * m], zeta)
        for m in (mu, -mu)
    ]
    if not (2 * mu).is_integer:
        return [e.subs(zeta, z) for e in M]
    for sign in (1, -1):
        a, b = _HALF + mu - sign * kappa, 1 + 2 * mu
        try:
            U = meijerg(((1 - a,), ()), ((0, 1 - b), ()), sign * zeta)
        # a parameter of G differs from another by a positive integer
        except ValueError:
            continue
        W = exp(-sign * zeta / 2) * (sign * zeta) ** (_HALF + mu) * U
        if _linearly_independent(M[0], W, zeta):
            return [M[0].subs(zeta, z), W.subs(zeta, z)]
    return None


def _linearly_independent(f: Expr, g: Expr, z: Symbol) -> bool:
    """Whether the Wronskian of f and g in z is not 0 at a random point (the
    parameters too): independent solutions of a second-order equation."""
    rng = random.Random(3)
    point = {s: Rational(rng.randint(31, 169), 100) for s in (f + g).free_symbols}
    try:
        value = complex((f * g.diff(z) - f.diff(z) * g).subs(point).evalf(30))
    except (TypeError, ValueError, ZeroDivisionError):
        return False
    return abs(value) > 1e-12


def _in_powers(I: Expr, x: Symbol) -> list[Expr] | None:
    """Two solutions of u'' + I u = 0 for I = A x**(2k - 2) + B x**(k - 2) + C
    x**(-2), x shifted where I is of degree 1 or 2: z = alpha x**k, u =
    x**((1 - k)/2) W(z); Bessel (u = sqrt(x) Z(z)) for B = 0, else Whittaker."""
    J, s = _shifted(I, x)
    terms = _power_terms(J, x)
    if terms is None or not 1 <= len(terms.keys() - {S(-2)}) <= 2:
        return None
    C = terms.pop(S(-2), S.Zero)
    p, q = _ordered_exponents(list(terms))
    k = (p + 2) / 2
    if simplify(k) == 0 or (q is not None and simplify(p - 2 * q - 2) != 0):
        return None
    mu = sqrt(_HALF**2 - C) / k
    if q is None:
        z = sqrt(terms[p]) / k * x**k
        solutions = [sqrt(x) * Z for Z in _bessel(mu, z)]
    else:
        # sqrt(a**2) as a: either sign of alpha gives solutions
        alpha = powdenest(2 * sqrt(-terms[p]) / k, force=True)
        W = _whittaker(terms[q] / (alpha * k**2), mu, alpha * x**k)
        if W is None:
            return None
        solutions = [w * x ** ((1 - k) / 2) for w in W]
    return [u.subs(x, x + s) for u in solutions]


def _ordered_exponents(exponents: list[Expr]) -> tuple[Expr, Expr | None]:
    """(p, q) with p = 2 q + 2 if the two exponents are so related, else in
    the given order; (p, None) for one exponent."""
    if len(exponents) == 1:
        return exponents[0], None
    p, q = exponents
    return (q, p) if simplify(p - 2 * q - 2) != 0 else (p, q)


def _in_exponentials(I: Expr, x: Symbol) -> list[Expr] | None:
    """Two solutions of u'' + I u = 0 for I = A exp(2 l x) + B exp(l x) + C:
    z = beta exp(l x), u = W(z)/sqrt(z); Bessel (u = Z(z)) for B = 0, else
    Whittaker."""
    terms = _exponential_terms(I, x)
    if terms is None:
        return None
    C = terms.pop(S.Zero, S.Zero)
    slopes = list(terms)
    if len(slopes) == 1:
        (p,) = slopes
        lam = p / 2
        return _bessel(sqrt(-C) / lam, sqrt(terms[p]) / lam * exp(lam * x))
    if len(slopes) != 2:
        return None
    p, q = slopes
    if simplify(p - 2 * q) != 0:
        p, q = q, p
    if simplify(p - 2 * q) != 0:
        return None
    beta = powdenest(2 * sqrt(-terms[p]) / q, force=True)
    z = beta * exp(q * x)
    W = _whittaker(terms[q] / (q**2 * beta), sqrt(-C) / q, z)
    return None if W is None else [w / sqrt(z) for w in W]


def _in_mathieu(I: Expr, x: Symbol) -> list[Expr] | None:
    """Two solutions of u'' + I u = 0 for I = A + B1 exp(l x) + B2 exp(-l x)
    (A + B cos(2 c x), sin, cosh, ...): Mathieu's equation u_zz + (a - 2 q
    cos 2z) u = 0 in z = i l x/2 + i log(B1/B)/2, B = B1 sqrt(B2/B1), a = -4
    A/l**2, q = 4 B/l**2; None if I is of another form.

    >>> from sympy import symbols
    >>> x, a, q = symbols("x a q")
    >>> _in_mathieu(-a + 2 * q * cosh(2 * x), x)
    [mathieuc(a, q, I*x), -mathieus(a, q, I*x)]
    """
    terms = _exponential_terms(I.rewrite(exp), x)
    if terms is None:
        return None
    A = terms.pop(S.Zero, S.Zero)
    if len(terms) != 2:
        return None
    l, m = terms
    if simplify(l + m) != 0:
        return None
    B = terms[l] * sqrt(cancel(terms[m] / terms[l]))
    z = S.ImaginaryUnit * (l * x + log(terms[l] / B)) / 2
    a, q = -4 * A / l**2, 4 * B / l**2
    return [mathieuc(a, q, z), mathieus(a, q, z)]


def mathieu_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr],
    x: Symbol,
    y: Expr,
    constants: tuple[Symbol, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y'' + P y' + Q y = 0 in Mathieu functions
    (handbook 2.1.4.9, 2.1.6.29): y = exp(-int P/2 dx) u with u'' + I u = 0,
    I = Q - P**2/4 - P'/2 (_in_mathieu); None if I is of no such form. Last
    of the linear methods: no numeric values (mpmath has no Mathieu
    functions), the solution holds symbolically.

    >>> from sympy import Function, integrate, symbols
    >>> x, a, q, c1, c2 = symbols("x a q C1 C2")
    >>> y = Function("y")(x)
    >>> mathieu_solution((S.Zero, a - 2 * q * cos(2 * x)), x, y, (c1, c2), integrate)
    Eq(y(x), C1*mathieuc(a, q, x) + C2*mathieus(a, q, x))
    """
    P, Q = coefficients
    c1, c2 = constants
    I = simplify(Q - P**2 / 4 - P.diff(x) / 2)
    if I.count_ops() > _SPECIAL_SIZE or (solutions := _in_mathieu(I, x)) is None:
        return None
    E = _exp_integral(-P / 2, x, quadrature) if P != 0 else S.One
    return Eq(y, E * (c1 * solutions[0] + c2 * solutions[1]))


def normal_form_solutions(I: Expr, x: Symbol) -> list[Expr] | None:
    """Two independent solutions of u'' + I u = 0 in Bessel or Whittaker
    functions (handbook 2.1.2, 2.1.3: z = alpha x**k or beta exp(l x) and
    u = W(z)/sqrt(z'), the Schwarzian of z in I), else None.

    Airy's equation u'' = x u:

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> normal_form_solutions(-x, x)
    [sqrt(x)*besselj(1/3, 2*I*x**(3/2)/3), sqrt(x)*bessely(1/3, 2*I*x**(3/2)/3)]
    """
    try:
        return _in_powers(I, x) or _in_exponentials(I, x)
    # sorting or comparing symbolic exponents (arbitrary functions, PZ 2.1.9.58)
    except TypeError:
        return None


def special_second_solution(
    coefficients: tuple[Expr, Expr],
    x: Symbol,
    y: Expr,
    constants: tuple[Symbol, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y'' + P y' + Q y = 0 in special functions
    (normal_form_solutions): y = exp(-int P/2 dx) u with u'' + I u = 0, I = Q
    - P**2/4 - P'/2; None if I is of no such form.

    >>> from sympy import Function, integrate, symbols
    >>> x, c1, c2 = symbols("x C1 C2")
    >>> y = Function("y")(x)
    >>> special_second_solution((S.Zero, -x), x, y, (c1, c2), integrate)
    Eq(y(x), C1*sqrt(x)*besselj(1/3, 2*I*x**(3/2)/3) + C2*sqrt(x)*bessely(1/3, 2*I*x**(3/2)/3))
    """
    P, Q = coefficients
    c1, c2 = constants
    I = simplify(Q - P**2 / 4 - P.diff(x) / 2)
    if I.count_ops() > _SPECIAL_SIZE:
        return None
    if (solutions := normal_form_solutions(I, x)) is not None:
        E = _exp_integral(-P / 2, x, quadrature) if P != 0 else S.One
        return Eq(y, E * (c1 * solutions[0] + c2 * solutions[1]))
    if (solutions := gauss_solutions(P, Q, x)) is not None:
        return Eq(y, c1 * solutions[0] + c2 * solutions[1])
    return None


def _indicial_roots(p0: Expr, q0: Expr) -> list[Expr]:
    """The exponents r of r (r - 1) + p0 r + q0 = 0, a double root twice."""
    r = Dummy("r")
    found = solve(r * (r - 1) + p0 * r + q0, r)
    # 0 first: no power of (x - xi) in front
    return found * 2 if len(found) == 1 else sorted(found, key=lambda e: (e != 0, str(e)))


def _riemann_exponents(P: Expr, Q: Expr, x: Symbol) -> tuple | None:
    """The finite singular points x1, x2 of y'' + P y' + Q y = 0 and the
    exponents at x1, x2 and infinity (y ~ x**(-tau)), or None if there are
    not exactly two finite singular points or one is irregular."""
    denominator = fraction(together(P))[1] * fraction(together(Q))[1]
    try:
        points = sorted(roots(Poly(denominator, x)), key=str)
    except PolynomialError:
        return None
    if len(points) != 2:
        return None
    limits = [
        (cancel((x - xi) * P).subs(x, xi), cancel((x - xi) ** 2 * Q).subs(x, xi)) for xi in points
    ]
    # at infinity, in 1/x: tau (tau + 1) - p0 tau + q0 = 0
    p0, q0 = limit(x * P, x, S.Infinity), limit(x**2 * Q, x, S.Infinity)
    limits.append((2 - p0, q0))
    if any(
        e.has(S.NaN, S.ComplexInfinity, S.Infinity, S.NegativeInfinity) for e in flatten(limits)
    ):
        return None
    exponents = [_indicial_roots(p0, q0) for p0, q0 in limits]
    if any(len(e) != 2 for e in exponents):
        return None
    return points, exponents


def gauss_solutions(P: Expr, Q: Expr, x: Symbol) -> list[Expr] | None:
    """Two independent solutions of y'' + P y' + Q y = 0 with regular singular
    points x1, x2 and infinity only (Riemann's P-symbol, handbook 2.1.2): y =
    (x - x1)**r (x - x2)**s 2F1(a, b; c; z), z = (x - x1)/(x2 - x1), a, b = r
    + s + tau, c = 1 + r - r', and z**(1 - c) 2F1(a - c + 1, b - c + 1; 2 - c;
    z); for c an integer (Legendre's equation: equal exponents at x1) the
    solutions at infinity z**(-a) 2F1(a, a - c + 1; a - b + 1; 1/z) and the
    same with a, b swapped. Checked at random points, None if they do not
    solve it or are dependent.

    Gauss's equation x (1 - x) y'' + (1/2 - 3 x) y' - y = 0:

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> gauss_solutions((S(1) / 2 - 3 * x) / (x * (1 - x)), -1 / (x * (1 - x)), x)
    [hyper((1, 1), (1/2,), x), sqrt(x)*hyper((3/2,), (), x)]
    """
    found = _riemann_exponents(P, Q, x)
    if found is None:
        return None
    pairs = [_gauss_pair(found, x, False)]
    if (symmetric := _symmetric_pair(P, Q, x, sum(found[0]) / 2)) is not None:
        pairs.append(symmetric)
    pairs.append(_gauss_pair(found, x, True))
    for solutions in pairs:
        if all(_solves(P, Q, u, x) for u in solutions) and _linearly_independent(
            solutions[0], solutions[1], x
        ):
            return solutions
    return None


def _gauss_pair(found: tuple, x: Symbol, at_infinity: bool) -> list[Expr]:
    """The two solutions of gauss_solutions from the singular points and
    exponents (_riemann_exponents): at x1, or at infinity."""
    (x1, x2), ((r, r2), (s, _), (tau, tau2)) = found
    a, b, c = r + s + tau, r + s + tau2, 1 + r - r2
    z = (x - x1) / (x2 - x1)
    factor = (x - x1) ** r * (x - x2) ** s
    if at_infinity:
        return [
            factor * z ** (-a) * hyper([a, a - c + 1], [a - b + 1], 1 / z),
            factor * z ** (-b) * hyper([b, b - c + 1], [b - a + 1], 1 / z),
        ]
    return [
        factor * hyper([a, b], [c], z),
        factor * z ** (1 - c) * hyper([a - c + 1, b - c + 1], [2 - c], z),
    ]


def _symmetric_pair(P: Expr, Q: Expr, x: Symbol, m: Expr) -> list[Expr] | None:
    """Solutions of y'' + P y' + Q y = 0 symmetric about the midpoint m of
    its singular points (u P and Q even in u = x - m, Legendre's equation):
    s = u**2 gives 4 s y_ss + (2 + 2 u P) y_s + Q y = 0 with the singular
    points 0 (exponents 0, 1/2), (x1 - m)**2 and infinity, solved at 0
    (_gauss_pair) and mapped back; None if it is not symmetric.

    >>> from sympy import symbols
    >>> t, nu = symbols("t nu")
    >>> _symmetric_pair(-2 * t / (1 - t**2), nu * (nu + 1) / (1 - t**2), t, S.Zero)[0]
    hyper((-nu/2, nu/2 + 1/2), (1/2,), t**2)
    """
    u, s = Dummy("u"), Dummy("s", positive=True)
    uP, Qu = cancel(u * P.subs(x, u + m)), cancel(Q.subs(x, u + m))
    if cancel(uP.subs(u, -u) - uP) != 0 or cancel(Qu.subs(u, -u) - Qu) != 0:
        return None
    Ps = cancel((2 + 2 * uP.subs(u, sqrt(s))) / (4 * s))
    Qs = cancel(Qu.subs(u, sqrt(s)) / (4 * s))
    found = _riemann_exponents(Ps, Qs, s)
    if found is None:
        return None
    # sqrt(s) = u, not |u|: the odd solution
    return [
        powdenest(e.subs(s, u**2), force=True).subs(u, x - m) for e in _gauss_pair(found, s, False)
    ]


def _solves(P: Expr, Q: Expr, u: Expr, x: Symbol) -> bool:
    """Whether u'' + P u' + Q u vanishes at a random point (the parameters
    too); the next of five points where a hypergeometric series does not
    converge (PZ 2.1.4.22)."""
    rng = random.Random(5)
    residual = u.diff(x, 2) + P * u.diff(x) + Q * u
    variables = sorted(residual.free_symbols, key=str)
    for _ in range(5):
        point = {v: Rational(rng.randint(31, 169), 100) for v in variables}
        try:
            value = complex(residual.subs(point).evalf(30))
            size = complex(u.subs(point).evalf(30))
        except NoConvergence:
            continue
        except (TypeError, ValueError, ZeroDivisionError):
            return False
        return abs(value) <= 1e-15 * max(1, abs(size))
    return False


# larger invariants I: simplify and the matching take long, and they are of
# no form here
_SPECIAL_SIZE = 200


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
    k b (see the module), or None: the first of exponential_solutions.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> exponential_solution([-2 / x**3, 2 / x**2, -2 / x], x)
    1/x
    """
    return next(exponential_solutions(a, x), None)


def exponential_solutions(a: Sequence[Expr], x: Symbol) -> Iterator[Expr]:
    """Each w = k b (see the module) with y = exp(int w dx) a solution of
    y^(n) + sum a_k y^(k) = 0, in the order found (repetitions possible).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> sorted(set(exponential_solutions([S.Zero, -S.One, S.Zero], x)), key=str)
    [-1, 0, 1]
    """
    n = len(a)
    t = Dummy("x", positive=True)
    k = Dummy("k")
    coefficients = [c.subs(x, t) for c in a]
    for b in _linear_bases(coefficients, t):
        B = _logarithmic_derivatives(k * b, n, t)
        residual = B[n] + Add(*(c * B[j] for j, c in enumerate(coefficients)))
        if not _may_have_common_root(residual, k, n, t):
            continue
        for root in _common_roots(residual, k, t):
            if (root != 0 or b == 1) and _vanishes([residual.subs(k, root)]):
                yield simplify(root * b.subs(t, x))


def first_integral(L: Expr, x: Symbol, ys: Sequence[Symbol]) -> Expr | None:
    """F(x, y, ..., y^(n-1)) with D F = L, D the total derivative (ys the
    symbols y, y', y'', ...), if L (of order n) is exact, else None: L is
    linear in its highest derivative y^(m), A its coefficient, F gets
    G = int A dy^(m-1), and L - D G (of lower order) continues; order 0
    must leave a function of x (PZ 3.4.3.35: y''' = a tanh(y) y' gives
    y'' - a log(cosh(y)) = C).

    >>> from sympy import symbols
    >>> x, y0, y1, y2, y3 = symbols("x y0:4")
    >>> first_integral(y0 * y3 + 3 * y1 * y2 + 1, x, [y0, y1, y2, y3])
    x + y0*y2 + y1**2
    >>> first_integral(y3 + y0**2, x, [y0, y1, y2, y3]) is None
    True
    """

    def total(f: Expr) -> Expr:
        return f.diff(x) + Add(*(ys[k + 1] * f.diff(ys[k]) for k in range(len(ys) - 1)))

    F, R = S.Zero, L
    for _ in range(len(ys) + 1):
        R = cancel(R)
        if R == 0:
            return F
        m = max((k for k, s in enumerate(ys) if R.has(s)), default=-1)
        if m == 0:
            return None
        if m < 0:
            integral = elementary_integral(R, x)
            return None if integral is None else F + integral
        A = R.diff(ys[m])
        if A.has(ys[m]):
            return None
        G = elementary_integral(A, ys[m - 1])
        if G is None:
            return None
        F, R = F + G, R - total(G)
    return None


def characteristic_basis(a: Sequence[Expr], x: Symbol) -> list[Expr] | None:
    """n solutions of y^(n) + sum a_k y^(k) = 0 with constant a_k
    (x^j e^(r x), r a root of multiplicity > j of the characteristic
    polynomial) or of Euler's equation, a_k = c_k / x^(n-k) (x^r log(x)^j,
    r a root of the indicial polynomial); None if neither or the roots are
    not all found.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> characteristic_basis([S.Zero, S.One, 2 * S.One], x)
    [exp(-x), x*exp(-x), 1]
    >>> characteristic_basis([S.Zero, 1 / x**2, 3 / x], x)
    [1, log(x), log(x)**2]
    >>> characteristic_basis([x, S.Zero, S.Zero], x) is None
    True
    """
    n = len(a)
    r = Dummy("r")
    euler = [cancel(c * x ** (n - k)) for k, c in enumerate(a)]
    constant = all(not c.has(x) for c in a)
    if constant:
        polynomial = r**n + Add(*(c * r**k for k, c in enumerate(a)))
    elif all(not c.has(x) for c in euler):
        polynomial = ff(r, n) + Add(*(c * ff(r, k) for k, c in enumerate(euler)))
    else:
        return None
    found = roots(expand(polynomial), r)
    if sum(found.values()) != n:
        return None
    return [
        x**j * exp(root * x) if constant else x**root * log(x) ** j
        for root, m in found.items()
        for j in range(m)
    ]


def symmetric_power(a: Sequence[Expr], x: Symbol) -> list[Expr] | None:
    """[b0, b1] with the products of m = 2 or 3 solutions of u'' + b1 u' + b0 u
    = 0 (u1**2, u1 u2, u2**2) the solutions of y^(m + 1) + sum a_k y^(k) = 0;
    None if it is no such equation. The operator of the products is L_(m + 1):
    L_0 = 1, L_1 = D, L_(k + 1) = (D + k b1) L_k + k (m - k + 1) b0 L_(k - 1).

    >>> from sympy import symbols
    >>> x, a, b = symbols("x a b")
    >>> symmetric_power([a, 2 * a * x + b, S.Zero], x)  # handbook 3.1.2.28
    [a*x/2 + b/4, 0]
    >>> symmetric_power([9 * x**2, S(10), 10 * x, S.Zero], x)  # u'' + x u = 0
    [x, 0]
    >>> symmetric_power([S.One, x, S.Zero], x) is None
    True
    """
    m = len(a) - 1
    if m not in (2, 3):
        return None
    b1 = a[m] / binomial(m + 1, 2)
    # the coefficient of y^(m - 1) in L_(m + 1), without b0 and that of b0
    square, slope, factor = (2, 1, 4) if m == 2 else (11, 4, 10)
    b0 = expand((a[m - 1] - square * b1**2 - slope * b1.diff(x)) / factor)
    before, last = [S.One], [S.Zero, S.One]
    for k in range(1, m + 1):
        new = [S.Zero] * (k + 2)
        for i, c in enumerate(last):
            new[i] += c.diff(x) + k * b1 * c
            new[i + 1] += c
        for i, c in enumerate(before):
            new[i] += k * (m - k + 1) * b0 * c
        before, last = last, new
    t = Dummy("x", positive=True)
    for c, d in zip(a, last, strict=False):
        terms = [*Add.make_args(expand(c)), *(-e for e in Add.make_args(expand(d)))]
        if not _vanishes([e.subs(x, t) for e in terms]):
            return None
    return [b0, b1]


def _theta_parts(a: Sequence[Expr], x: Symbol) -> dict[Expr, Poly] | None:
    """{e: P_e} with x**n (D^n + sum a_k D^k) = sum x**e P_e(theta), theta = x
    D, for coefficients that are sums of powers of x, else None.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> [(e, P.as_expr().factor()) for e, P in _theta_parts([-a * x, S.Zero, S.Zero], x).items()]
    [(4, -a), (0, _theta*(_theta - 2)*(_theta - 1))]
    """
    n, theta = len(a), Dummy("theta")
    parts: dict[Expr, Expr] = {}
    for k, c in enumerate((*a, S.One)):
        terms = _power_terms(expand(c * x ** (n - k)), x)
        if terms is None:
            return None
        for e, coefficient in terms.items():
            parts[e] = parts.get(e, S.Zero) + coefficient * ff(theta, k)
    polynomials = {e: Poly(expand_func(P), theta) for e, P in parts.items()}
    return {e: P for e, P in polynomials.items() if not P.is_zero}


def _all_roots(P: Poly) -> list[Expr] | None:
    """The roots of P with multiplicity, None if there is no simple form."""
    found = roots(P, cubics=False, quartics=False)
    if sum(found.values()) != P.degree():
        return None
    return [r for r, k in found.items() for _ in range(k)]


def _pfq(above: Sequence[Expr], below: Sequence[Expr], z: Expr) -> Expr:
    """hyper(above, below, z), a polynomial if it ends, 0F0, 0F1(1/2) and
    0F1(3/2) as exp, cosh, sinh.

    >>> from sympy import symbols
    >>> z = symbols("z")
    >>> _pfq([S.Zero], [S.Half], z), _pfq([S(-1), S(2)], [S(3)], z)
    (1, 1 - 2*z/3)
    >>> _pfq([S(3)], [S(3)], z), _pfq([S(2)], [S(2), S.Half], z)
    (exp(z), cosh(2*sqrt(z)))
    """
    above, below = list(above), list(below)
    ends = [-p for p in above if p.is_integer and p.is_nonpositive]
    if ends and min(ends) <= 10:
        return Add(
            *(
                Mul(*(rf(p, k) for p in above))
                / Mul(*(rf(p, k) for p in below))
                / factorial(k)
                * z**k
                for k in range(int(min(ends)) + 1)
            )
        )
    for p in list(above):
        if p in below:
            above.remove(p)
            below.remove(p)
    if not above and not below:
        return exp(z)
    if not above and below == [S.Half]:
        return cosh(2 * sqrt(z))
    if not above and below == [Rational(3, 2)]:
        return sinh(2 * sqrt(z)) / (2 * sqrt(z))
    return hyper(above, below, z)


def _exponential_basis(r: Sequence[Expr], m: Expr, q: Expr, x: Symbol) -> list[Expr] | None:
    """x**c exp(k x**h), k**n = q/h**n, solving prod (theta - r_i) y = q x**m y
    for the exponents r = c, c + h, ..., c + (n - 1) h, h = m/n; else None.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _exponential_basis([S(2), S.Zero], S(4), a, x)  # x y'' = y' + a x**3 y
    [exp(sqrt(a)*x**2/2), exp(-sqrt(a)*x**2/2)]
    >>> _exponential_basis([S(1), S.Zero], S(4), a, x) is None
    True
    """
    n = len(r)
    h = m / n
    steps = set(range(n))
    c = next((c for c in r if {cancel((e - c) / h) for e in r} == steps), None)
    if c is None:
        return None
    unit = Dummy("unit")
    k = q ** Rational(1, n) / h
    return [x**c * exp(expand(u * k) * x**h) for u in reversed(list(roots(unit**n - 1, unit)))]


def hypergeometric_solutions(
    a: Sequence[Expr], R: Expr, x: Symbol
) -> tuple[list[Expr], Expr] | None:
    """A basis and a particular solution of y^(n) + sum a_k y^(k) = R in
    generalized hypergeometric functions: x**n times the equation is P(theta)
    y + x**m Q(theta) y = r, theta = x D, P of degree n with roots r_i no two of
    which differ by a multiple of m (else logarithms), Q with roots s_j: y =
    x**r_i pFq((r_i - s_j)/m; 1 + (r_i - r_k)/m; z), z = -q0/p0 m**(p - n)
    x**m; r a sum of powers of x (handbook 3.1.2.7, 125 to 128). Elementary
    basis where _exponential_basis has one. Else None.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> hypergeometric_solutions([-a * x, S.Zero, S.Zero], S.Zero, x)[0][0]
    x**2*hyper((), (5/4, 3/2), a*x**4/64)
    """
    n = len(a)
    parts = _theta_parts(a, x)
    right = _power_terms(expand(R * x**n), x) if R != 0 else {}
    if parts is None or right is None or len(parts) != 2:
        return None
    (e, P), (f, Q) = sorted(parts.items(), key=lambda item: -item[1].degree())
    m = expand(f - e)
    r, s = _all_roots(P), _all_roots(Q)
    if P.degree() != n or r is None or s is None:
        return None
    if any(cancel((p - q) / m).is_integer for p, q in combinations(r, 2)):
        return None
    z = -Q.LC() / P.LC() * m ** (len(s) - n) * x**m

    def series(start: Expr, lower: Sequence[Expr], upper: Sequence[Expr]) -> Expr:
        above = [*upper, *(cancel((start - q) / m) for q in s)]
        below = [cancel(1 + (start - q) / m) for q in lower]
        return x**start * _pfq(above, below, z)

    basis = _exponential_basis(r, m, -Q.LC() / P.LC(), x) if not s else None
    if basis is None:
        basis = [series(q, [*r[:i], *r[i + 1 :]], []) for i, q in enumerate(r)]
    particular = S.Zero
    for power, coefficient in right.items():
        # a single power, P(end) = 0 (3.1.2.157, y = -b/(a x**2))
        end = expand(power - f)
        if cancel(P.eval(end)) == 0 and (value := cancel(Q.eval(end))) != 0:
            particular += coefficient / value * x**end
            continue
        start = expand(power - e)
        # P(start + k m) = 0 for a k >= 0 (not known for symbols: generic)
        steps = [cancel((q - start) / m) for q in r]
        if any(k.is_integer and k.is_negative is not True for k in steps):
            return None
        particular += coefficient / P.eval(start) * series(start, r, [S.One])
    return basis, particular


def _special_higher_order(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    a: Sequence[Expr],
    R: Expr,
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """linear_solution for order >= 3 by the factors of kernel_factor or
    kernel_left_factor, by symmetric_power (R = 0) or by
    hypergeometric_solutions."""
    for factorization in (kernel_factor, kernel_left_factor):
        if (factors := factorization(a, x)) is not None:
            solution = _solution_by_kernel_factor(factors, R, x, y, constants, quadrature)
            if solution is not None:
                return solution
    if R == 0 and (b := symmetric_power(a, x)) is not None:
        two = linear_solution(b, S.Zero, x, y, constants[:2], quadrature)
        if two is not None:
            u, v = (two.rhs.subs({c: int(c == d) for c in constants[:2]}) for d in constants[:2])
            m = len(a) - 1
            products = (u ** (m - k) * v**k for k in range(m + 1))
            return Eq(y, Add(*(c * p for c, p in zip(constants, products, strict=True))))
    if (found := hypergeometric_solutions(a, R, x)) is None:
        return None
    basis, particular = found
    return Eq(y, Add(*(c * b for c, b in zip(constants, basis, strict=True))) + particular)


def _numerically_singular(M: Matrix, rng: random.Random) -> bool:
    """Whether M, its parameters at random values, has a null space: the
    smallest singular value at 30 digits below 1e-20 (the symbolic null
    space of a matrix in parameters and transcendental numbers may not end).

    >>> from sympy import Matrix, symbols
    >>> a = symbols("a")
    >>> _numerically_singular(Matrix([[a, 2 * a], [1, 2]]), random.Random(3))
    True
    >>> _numerically_singular(Matrix([[a, 0], [0, 1]]), random.Random(3))
    False
    """
    values = {s: Rational(rng.randint(31, 169), 100) for s in M.free_symbols}
    with mpmath.workdps(30):
        try:
            A = mpmath.matrix(
                [[mpmath.mpmathify(e.subs(values).evalf(30)) for e in row] for row in M.tolist()]
            )
            singular = list(mpmath.svd_r(A, compute_uv=False))
        except (TypeError, ValueError, ZeroDivisionError, OverflowError):
            return True
        return min(singular) < mpmath.mpf("1e-20") * max([1, *singular])


def polynomial_solution(a: Sequence[Expr], x: Symbol, degree: int = 3) -> Expr | None:
    """A polynomial P of degree <= degree, the lowest, with y = P a solution
    of y^(n) + sum a_k y^(k) = 0 (PZ 3.1.9.40: y = x), or None. Its
    coefficients from the null space of the residual at random points (an
    arbitrary function there p + q exp(r u), as in _vanishes), P checked by
    _vanishes.

    >>> from sympy import Function, symbols
    >>> x, a, b = symbols("x a b")
    >>> f = Function("f")(x)
    >>> polynomial_solution([-a * f, (a * x + b) * f, S.Zero], x)
    a*x + b
    >>> polynomial_solution([S.One, S.Zero, S.Zero], x) is None
    True
    """
    n = len(a)
    rng = random.Random(3)

    def number() -> Rational:
        return Rational(rng.randint(31, 169), 100)

    functions = sorted(set().union(*(c.atoms(AppliedUndef) for c in a)), key=str)
    for d in range(degree + 1):
        c = symbols(f"c0:{d + 1}", cls=Dummy)
        P = Add(*(c[j] * x**j for j in range(d + 1)))
        L = P.diff(x, n) + Add(*(a[k] * P.diff(x, k) for k in range(n)))
        equations = []
        try:
            for _ in range(d + 3):
                concrete = {
                    f: number() + number() * exp(number() * Add(*f.args)) for f in functions
                }
                equations.append(L.subs(concrete).doit().subs(x, number()))
            M, _ = linear_eq_to_matrix(equations, c)
            if not _numerically_singular(M, rng):
                continue
            null = M.nullspace(simplify=True)
        # OverflowError: rational powers with large exponents (PZ 4.1.4.1)
        except (ValueError, TypeError, NotImplementedError, OverflowError):
            continue
        for v in null:
            candidate = factor_terms(
                fraction(together(Add(*(v[j] * x**j for j in range(d + 1)))))[0]
            )
            residual = candidate.diff(x, n) + Add(*(a[k] * candidate.diff(x, k) for k in range(n)))
            if candidate != 0 and _vanishes([residual]):
                return candidate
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
    known: Sequence[Expr] = (),
) -> Eq | None:
    """The general solution of y^(n) + sum a_k y^(k) = R by exponential
    solutions and reduction of order (see the module), else None; constants
    C1 ... Cn. known: w = y'/y of solutions y found before (of order 2 the
    particular solution of the Riccati equation). Where the reduced equation
    is not solved, a second exponential solution y2 gives one of it,
    (y2/y1)' (PZ 3.1, #218). circular_solutions first if n - 1 of them are
    known, else after the other solutions.

    >>> from sympy import Function, integrate, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> c = symbols("C1:4")
    >>> linear_solution([S.Zero, S.Zero, S.Zero], S.Zero, x, y, c, integrate)
    Eq(y(x), C1 + C2*x + C3*x**2)
    """
    n = len(a)
    if n == 1:
        E = _exp_integral(-a[0], x, quadrature)
        return Eq(y, E * (constants[0] + quadrature(_simplified(R / E), x)))
    if n == 2:
        return _linear_second_order((a[1], a[0], R), x, y, tuple(constants[:2]), quadrature, known)
    if not known and (basis := characteristic_basis(a, x)) is not None:
        if R == 0:
            return Eq(y, Add(*(c * b for c, b in zip(constants, basis, strict=True))))
        known = [cancel(b.diff(x) / b) for b in basis]
    circular = [] if known else [_normal(f.diff(x) / f, x) for f in circular_solutions(a, x)]
    if len(circular) >= n - 1:
        known = circular
    if not known:
        solution = _special_higher_order(a, R, x, y, constants, quadrature)
        if solution is not None:
            return solution
    solution = _reduced_solution(a, R, x, y, constants, quadrature, known)
    if solution is None and circular and not known:
        solution = _reduced_solution(a, R, x, y, constants, quadrature, circular)
    if solution is None:
        solution = _solution_by_right_factors(a, R, x, y, constants, quadrature)
    return solution


def _solution_by_kernel_factor(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    factors: tuple[list[Expr], list[Expr]],
    R: Expr,
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """Q M y = R as Q u = R, then M y = u (factors Q, M by kernel_factor)."""
    Q, M = factors
    m = len(M) - 1
    first = linear_solution(Q[:-1], R, x, y, constants[m:], quadrature)
    if first is None:
        return None
    return linear_solution(M[:-1], first.rhs, x, y, constants[:m], quadrature)


def _by_variation(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    a: Sequence[Expr],
    R: Expr,
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """y'' + a1 y' + a0 y = R by the solutions y1, y2 for R = 0 (Bessel
    functions, ...) and variation of the constants, the integrals not evaluated."""
    homogeneous = linear_solution(a, S.Zero, x, y, constants, quadrature)
    if homogeneous is None:
        return None
    y1, y2 = (homogeneous.rhs.subs({c: int(c == d) for c in constants}) for d in constants)
    g = R / (y1 * y2.diff(x) - y1.diff(x) * y2)
    particular = y2 * Integral(y1 * g, x) - y1 * Integral(y2 * g, x)
    return Eq(y, homogeneous.rhs + particular)


def _rational_operator(a: Sequence[Expr], x: Symbol) -> LinearOperator | None:
    """D^n + sum a_k D^k if the a_k are rational in x, else None."""
    if not all(c.is_rational_function(x) for c in a):
        return None
    return LinearOperator((*a, S.One), x)


def _right_factors(L: LinearOperator) -> list[LinearOperator]:
    """L.right_factors(), [] where that fails (too many combinations, or SymPy
    does not see that a coefficient with radicals is 0)."""
    try:
        return L.right_factors()
    except (NotImplementedError, ArithmeticError, PolynomialError):
        return []


def _solution_by_right_factors(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    a: Sequence[Expr],
    R: Expr,
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """linear_solution for order >= 3 and coefficients rational in x: by the
    first-order right factors D - w (for R = 0 and n of them the basis exp(int
    w dx)); for order 3 and R = 0 by the irreducible right factor M of order
    2, L = (D - v) M: solutions y1, y2 of M y = 0 and y3 of M y = exp(int v
    dx), by variation of the constants.

    >>> from sympy import Function, integrate, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> c = symbols("C1:4")
    >>> solution = _solution_by_right_factors([-S.One, -x, S.Zero], S.Zero, x, y, c, integrate)
    >>> solution.rhs.coeff(c[0])  # y'' = x y
    sqrt(x)*besselj(1/3, 2*I*x**(3/2)/3)
    >>> _solution_by_right_factors([-2 * S.One, -4 * x, S.Zero], S.Zero, x, y, c, integrate)
    """
    L = _rational_operator(a, x)
    if L is None:
        return None
    if factors := _right_factors(L):
        known = [-f.coefficients[0] for f in factors]
        if R == 0 and len(known) == len(a):
            # their solutions are linearly independent (right_factors)
            basis = (_exp_integral(w, x, quadrature) for w in known)
            return Eq(y, Add(*(c * b for c, b in zip(constants, basis, strict=True))))
        return _reduced_solution(a, R, x, y, constants, quadrature, known)
    if R != 0 or not (second := L.second_order_right_factors()):
        return None
    M = second[0]
    two = linear_solution(M.coefficients[:2], S.Zero, x, y, constants[:2], quadrature)
    if two is None:
        return None
    y1, y2 = (two.rhs.subs({c: int(c == d) for c in constants[:2]}) for d in constants[:2])
    v = -L.divmod_right(M)[0].coefficients[0]
    # exp(int v dx) over the Wronskian of y1 and y2, up to a constant factor
    g = _exp_integral(v + M.coefficients[1], x, quadrature)
    y3 = y2 * quadrature(_simplified(y1 * g), x) - y1 * quadrature(_simplified(y2 * g), x)
    return Eq(y, constants[0] * y1 + constants[1] * y2 + constants[2] * y3)


def _reduced_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    a: Sequence[Expr],
    R: Expr,
    x: Symbol,
    y: Expr,
    constants: Sequence[Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
    known: Sequence[Expr],
) -> Eq | None:
    # order n >= 3: y = y1 u, y1 from known, an exponential or a polynomial solution
    n = len(a)
    found = exponential_solutions(a, x)
    w = known[0] if known else next(found, None)
    if w is not None:
        y1 = _exp_integral(w, x, quadrature)
    elif (P := polynomial_solution(a, x)) is not None:
        w, y1 = cancel(P.diff(x) / P), P
    else:
        return None

    def reduced_known(others: Iterable[Expr]) -> list[Expr]:
        # y2/y1 = exp(int d), d = w2 - w: its derivative v = d exp(int d), v'/v = d'/d + d
        differences = [d for o in others if (d := cancel(o - w)) != 0]
        return [cancel(d.diff(x) / d + d) for d in differences]

    def attempt(others: Iterable[Expr]) -> Eq | None:
        return linear_solution(
            _reduced_order(a, w, x),
            _simplified(R / y1),
            x,
            y,
            constants[: n - 1],
            quadrature,
            reduced_known(others),
        )

    reduced = attempt(known[1:])
    if reduced is None and (more := [*known[1:], *found]):
        reduced = attempt(more)
    if reduced is None:
        return None
    v = expand(reduced.rhs)
    parts = [v.coeff(c) for c in constants[: n - 1]]
    rest = v - Add(*(c * p for c, p in zip(constants[: n - 1], parts, strict=True)))
    integral = Add(*(c * quadrature(p, x) for c, p in zip(constants[: n - 1], parts, strict=True)))
    if rest != 0:
        integral += quadrature(rest, x)
    return Eq(y, y1 * (constants[n - 1] + integral))


def _linear_second_order(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr, Expr],
    x: Symbol,
    y: Expr,
    constants: tuple[Symbol, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
    known: Sequence[Expr],
) -> Eq | None:
    """y'' + P y' + Q y = R by a known particular solution w0 of its Riccati
    equation, _second_solution, a changed variable, Mathieu functions."""
    for w0 in known:
        if (
            solution := linear_second_solution(coefficients, x, y, constants, quadrature, w0)
        ) is not None:
            return solution
    solution = _second_solution(coefficients, x, y, constants, quadrature)
    if (
        solution is None
        and (L := _rational_operator((coefficients[1], coefficients[0]), x))
        and (factors := _right_factors(L))
    ):
        w0 = -factors[0].coefficients[0]
        solution = linear_second_solution(coefficients, x, y, constants, quadrature, w0)
    if solution is None:
        solution = changed_variable_solution(coefficients, x, y, constants, quadrature)
    if solution is None and coefficients[2] == 0:
        solution = mathieu_solution(coefficients[:2], x, y, constants, quadrature)
    if solution is None and coefficients[2] != 0:
        P, Q, R = coefficients
        solution = _by_variation([Q, P], R, x, y, constants, quadrature)
    return solution


def _split_powers(e: Expr, x: Symbol, power: Callable[[Expr, Expr], Expr]) -> Expr:
    """e with each b**(k r + ...), b**r not rational in x and k a number, as
    the product of power(b**r, k), inner powers first."""

    def split(p: Expr) -> Expr:
        base, exponent = p.as_base_exp()
        result = S.One
        for part in Add.make_args(expand(exponent)):
            degree, rest = part.as_coeff_Mul()
            result *= power(base**rest, degree)
        return result

    return e.replace(lambda p: isinstance(p, (Pow, exp)) and p.has(x), split)


def _symbolic_powers(e: Expr, x: Symbol) -> set[Expr]:
    """The kernels b**r of _split_powers in e, r with a symbol: x**n, exp(l x).

    >>> from sympy import exp, symbols
    >>> x, n, l = symbols("x n l")
    >>> sorted(_symbolic_powers(x ** (2 * n - 2) + exp(3 * l * x), x), key=str)
    [exp(l*x), x**n]
    """
    kernels = set()

    def power(kernel: Expr, degree: Expr) -> Expr:
        if kernel.has(x) and not kernel.as_base_exp()[1].is_number:
            kernels.add(kernel)
        return kernel**degree

    _split_powers(e, x, power)
    return kernels


def _new_variable(
    I: Expr, x: Symbol, T: Symbol
) -> Iterator[tuple[Expr, Expr, Callable[[Expr], Expr]]]:
    """New variables t for u'' + I u = 0 as (t, t', e(x) -> e(T)): undefined
    functions g(x), int g dx, int dx/g; log(x), atan(x), ...; x**n, exp(l x);
    1/x; the quotient b/c of b**(n - 4)/c**n (handbook 2.1.2.241)."""

    def direct(g: Expr) -> Callable[[Expr], Expr]:
        return lambda e: e.subs(g, T)

    def kernel(g: Expr) -> Callable[[Expr], Expr]:
        return lambda e: _split_powers(e, x, lambda b, k: T**k if b == g else b**k)

    def functions(*kinds: type) -> list[Expr]:
        return sorted((g for g in I.atoms(*kinds) if g.has(x)), key=str)

    for g in functions(AppliedUndef):
        yield g, g.diff(x), direct(g)
        for t1 in (g, 1 / g):
            rho = Dummy("rho")
            yield Integral(t1.subs(x, rho), (rho, x)), t1, lambda e: e
    for g in functions(log, InverseTrigonometricFunction):
        yield g, g.diff(x), direct(g)
    powers = sorted(_symbolic_powers(I, x), key=str)
    bases = sorted({b for g in powers if (b := g.as_base_exp()[0]).has(x)}, key=str)
    for b, c in permutations(bases, 2):
        yield b / c, (b / c).diff(x), partial(_quotient_as, b, c, T)
    for g in powers:
        yield g, g.diff(x), kernel(g)
    if I.has(1 / x):
        yield 1 / x, -1 / x**2, lambda e: e.subs(x, 1 / T)


def _quotient_as(b: Expr, c: Expr, T: Symbol, e: Expr) -> Expr:
    """e with b**r = T**r c**r for symbolic exponents r.

    >>> from sympy import symbols
    >>> x, a, n, T = symbols("x a n T")
    >>> _quotient_as(x + a, x, T, (x + a) ** (n - 4) * x ** (4 - n))
    T**(n - 4)
    """

    def quotient(p: Expr) -> Expr:
        exponent = p.as_base_exp()[1]
        return T**exponent * c**exponent

    replaced = e.replace(lambda p: p.is_Pow and p.base == b and not p.exp.is_number, quotient)
    return simplify(powsimp(replaced))


def function_variable_solutions(P: Expr, Q: Expr, x: Symbol) -> list[Expr] | None:
    """u1, u2 with y = exp(-int P/2 dx) u for y'' + P y' + Q y = 0 by a new
    variable t (_new_variable: a function g(x) in the coefficients, handbook
    2.1.9.76, 84 to 91, 2.1.5.5 to 8): u = v/sqrt(t'), v'' + J v = 0 in t with
    J = (I - S/2)/t'**2, S the Schwarzian of t, constant or solved by
    normal_form_solutions; None if there is no such t.

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> g = Function("g")(x)
    >>> function_variable_solutions(g.diff(x) / g, a**2 / g**2, x)[0]
    exp(I*a*Integral(1/g(_rho), (_rho, x)))/sqrt(1/g(x))
    """
    I = expand(Q - P**2 / 4 - P.diff(x) / 2)
    T = Dummy("T")
    for t, t1, to_T in _new_variable(I, x, T):
        ratio = _normal(t1.diff(x) / t1, x)
        J = to_T(_normal((I - ratio.diff(x) / 2 + ratio**2 / 4) / t1**2, x))
        if J.has(x) or (v := _in_new_variable(J, T)) is None:
            continue
        return [e.subs(T, t) / sqrt(t1) for e in v]
    return None


def _in_new_variable(J: Expr, T: Symbol) -> list[Expr] | None:
    """Two solutions of v'' + J v = 0, J constant or as normal_form_solutions."""
    if J.has(T):
        # a symbol for a symbolic constant factor, k/(T**n (a d - b c)**2)
        # (2.1.3.47); a number may give special cases (2.1.5.8)
        factor, rest = J.as_independent(T, as_Add=False)
        k = Dummy("k") if factor.free_symbols else factor
        v = normal_form_solutions(k * rest, T) or _in_mathieu(k * rest, T)
        return None if v is None else [e.subs(k, factor) for e in v]
    if J == 0:
        return [S.One, T]
    k = powdenest(sqrt(-J), force=True)
    return [exp(k * T), exp(-k * T)]


def _second_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr, Expr],
    x: Symbol,
    y: Expr,
    constants: tuple[Symbol, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """y'' + P y' + Q y = R by linear_second_solution (w0 by kernel_particular or
    riccati_particular), a left factor, for R = 0 also by a new variable and
    special_second_solution."""
    P, Q, R = coefficients
    w = kernel_particular(P, Q, x)
    if w is None:
        w = riccati_particular(-S.One, -P, -Q, x)
    if w is not None:
        return linear_second_solution(coefficients, x, y, constants, quadrature, w)
    # after the search for w: the left factor may be slow (PZ 3.1.8.81)
    if (factors := kernel_left_factor([Q, P], x)) is not None:
        solution = _solution_by_kernel_factor(factors, R, x, y, constants, quadrature)
        if solution is not None:
            return solution
    if R != 0:
        return None
    if (u := function_variable_solutions(P, Q, x)) is not None:
        E = _exp_integral(-P / 2, x, quadrature)
        return Eq(y, constants[0] * E * u[0] + constants[1] * E * u[1])
    return special_second_solution((P, Q), x, y, constants, quadrature)


def _common_argument(e: Expr, x: Symbol) -> Expr | None:
    """u = c x with c free of x such that every trigonometric and hyperbolic
    function in e has an argument k u, k an integer; None if there is none."""
    arguments = {f.args[0] for f in e.atoms(TrigonometricFunction, HyperbolicFunction)}
    if not arguments:
        return None
    first = next(iter(arguments))
    if first.diff(x).has(x) or first.subs(x, 0) != 0:
        return None
    q = 1
    for argument in arguments:
        ratio = cancel(argument / first)
        if not ratio.is_Rational:
            return None
        q = ilcm(q, ratio.q)
    return first / q


def _new_variables(e: Expr, u: Expr, t: Symbol) -> list[tuple[Expr, Expr]]:
    """Candidates (g, h) for t = g(u), u = h(t)."""
    if e.has(HyperbolicFunction):
        if e.has(TrigonometricFunction):
            return []
        return [
            (sinh(u), asinh(t)),
            (cosh(u), acosh(t)),
            (tanh(u), atanh(t)),
            (exp(u), log(t)),
            (exp(2 * u), log(t) / 2),
            (coth(u), acoth(t)),
            (sinh(u) ** 2, asinh(sqrt(t))),
        ]
    return [
        (sin(u), asin(t)),
        (cos(u), acos(t)),
        (tan(u), atan(t)),
        (cot(u), acot(t)),
        (sin(u) ** 2, asin(sqrt(t))),
    ]


def changed_variables(
    coefficients: tuple[Expr, Expr, Expr], x: Symbol, t: Symbol
) -> Iterator[tuple[Expr, tuple[Expr, Expr, Expr]]]:
    """For y'' + P y' + Q y = R with coefficients in trigonometric or
    hyperbolic functions of one argument u = c x: t = g(u) and the
    coefficients of the equation in t, y_tt + (g'' + P g')/g'**2 y_t +
    Q/g'**2 y = R/g'**2, for each g of _new_variables that makes them
    rational in t.

    >>> from sympy import symbols
    >>> x, t = symbols("x t")
    >>> next(changed_variables((sin(x) / cos(x), S.Zero, S.Zero), x, t))
    (sin(x), (0, 0, 0))
    """
    u = _common_argument(Add(*coefficients), x)
    if u is None:
        return
    # multiples of u only: expand_trig writes tanh(3 a x) in tanh(a x) (2.1.4.23)
    U, k = Dummy("u"), u.diff(x)
    coefficients = tuple(expand_trig(c.subs(x, U / k)).subs(U, u) for c in coefficients)
    P, Q, R = coefficients
    for g, h in _new_variables(Add(*coefficients), u, t):
        back = h / u.diff(x)
        g1, g2 = g.diff(x), g.diff(x, 2)
        new = tuple(
            cancel(together(c.subs(x, back))) for c in ((g2 + P * g1) / g1**2, Q / g1**2, R / g1**2)
        )
        if all(c.is_rational_function(t) for c in new):
            yield g, new


def changed_variable_solution(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    coefficients: tuple[Expr, Expr, Expr],
    x: Symbol,
    y: Expr,
    constants: tuple[Symbol, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of y'' + P y' + Q y = R with coefficients in
    trigonometric or hyperbolic functions (handbook 2.1.4, 2.1.6) by the
    equation in t of changed_variables, solved as one with rational
    coefficients; None if none is solved.

    >>> from sympy import Function, integrate, symbols
    >>> x, c1, c2 = symbols("x C1 C2")
    >>> y = Function("y")(x)
    >>> changed_variable_solution((sin(x) / cos(x), S.Zero, S.Zero), x, y, (c1, c2), integrate)
    Eq(y(x), C1 + C2*sin(x))
    """
    t = Dummy("t")
    Y = Function("Y")(t)  # pylint: disable=not-callable
    for g, new in changed_variables(coefficients, x, t):
        solution = _second_solution(new, t, Y, constants, quadrature)
        if solution is not None:
            # integrate's exp_polar(I*pi) in 2F1 arguments (PZ 2.1.4.24): -1
            return Eq(y, solution.rhs.replace(exp_polar, exp).subs(t, g))
    return None


def _exponents(e: Expr, t: Symbol) -> set[Expr]:
    """The exponents k of the powers t**k in the terms of e."""
    found = set()
    for term in Add.make_args(expand(e)):
        for factor in Mul.make_args(term):
            base, k = factor.as_base_exp()
            if base == t:
                found.add(k)
    return found


def _shape(e: Expr, t: Symbol, unknowns: Sequence[Symbol]) -> set:
    """The kinds of t-dependent parts of e: functions by name, powers by
    whether the base is t and by the exponent (an exponent holding an
    unknown is any). Equal shapes are needed for f = phi; the comparison is
    cheap, solving for the unknowns is not."""
    kinds: set = set()
    for part in preorder_traversal(e):
        if not getattr(part, "has", None) or not part.has(t) or part == t:
            continue
        if part.is_Pow and not part.exp.is_Integer:
            # sqrt(u) and 1/sqrt(u) alike: a sum may be one fraction
            exponent = "any" if part.exp.has(*unknowns) else abs(part.exp)
            kinds.add(("pow", part.base == t, exponent))
        elif part.is_Function:
            kinds.add(type(part).__name__)
    return kinds


def _eliminated(equations: list[Expr], unknowns: list[Symbol]) -> list[dict]:
    """Solutions of a small polynomial system by elimination: an equation
    linear in an unknown gives it, else an equation in one unknown gives its
    roots; solve on the whole system (Groebner bases over the equation's
    parameters) is slow.

    >>> from sympy import symbols
    >>> u, v, c = symbols("u v c")
    >>> _eliminated([u * (v + 2) - c, v**2 - 4], [u, v])
    [{u: c/4, v: 2}]
    """
    equations = [e for e in (expand(e) for e in equations) if e != 0]
    if not unknowns:
        return [{}] if not equations else []
    for e in equations:
        for u in unknowns:
            if e.has(u) and Poly(e, u).degree() == 1 and not (c := e.coeff(u)).has(*unknowns):
                value = -e.subs(u, 0) / c
                rest = [v for v in unknowns if v != u]
                return [
                    {**s, u: value.subs(s)}
                    for s in _eliminated([q.subs(u, value) for q in equations if q != e], rest)
                ]
    for e in equations:
        inside = [u for u in unknowns if e.has(u)]
        if len(inside) == 1:
            u = inside[0]
            rest = [v for v in unknowns if v != u]
            found = []
            for root in solve(e, u):
                found += [
                    {**s, u: root}
                    for s in _eliminated([q.subs(u, root) for q in equations if q != e], rest)
                ]
            return found
    return []


def _growth(e: Expr, t: Symbol) -> tuple[Expr, complex | None] | None:
    """e ~ c t**k for large t: k (rounded to a quarter) and c, c only where
    it does not depend on the other symbols (two random choices agree);
    None where e cannot be evaluated. A cheap test before solving for
    unknowns inside roots.

    >>> from sympy import symbols
    >>> t, a = symbols("t a")
    >>> _growth(3 * t / 8 + sqrt(t**2 + a**2), t)[0], _growth(a / sqrt(t**2 + a), t)
    (1, (-1, None))
    """
    found: list[tuple[Rational, complex]] = []
    for seed in (4, 5):
        rng = random.Random(seed)
        values = {
            v: Rational(rng.randint(31, 169), 100) for v in sorted(e.free_symbols - {t}, key=str)
        }
        try:
            f = lambdify([t], e.subs(values), modules="mpmath")
            with mpmath.workdps(30):
                near, far = (complex(f(mpmath.mpf(10) ** k)) for k in (6, 12))
        except (ZeroDivisionError, ValueError, TypeError, OverflowError):
            return None
        if not (mpmath.isfinite(near) and mpmath.isfinite(far)) or near == 0 or far == 0:
            return None
        k = Rational(round(4 * mpmath.log(abs(far) / abs(near)) / mpmath.log(10**6)), 4)
        found.append((k, far / 10 ** (12 * float(k))))
    (k, c), (k2, c2) = found[0], found[1]
    if k != k2:
        return None
    return k, c if abs(c - c2) <= 1e-6 * abs(c) else None


def _growths_differ(phi: Expr, g: Expr, t: Symbol) -> bool:
    """Whether phi and g grow differently for large t (_growth)."""
    p, q = _growth(phi, t), _growth(g, t)
    if p is None or q is None:
        return False
    if p[0] != q[0]:
        return True
    return p[1] is not None and q[1] is not None and abs(p[1] - q[1]) > 1e-6 * abs(p[1])


def _by_coefficients(phi: Expr, g: Expr, rest: Sequence[Symbol], t: Symbol) -> list[dict]:
    """The unknowns from the coefficients of the t-dependent factors of the
    numerator of phi - g; where a factor holds an unknown (sqrt(t**2 + a**2))
    by match, else from phi = g at t = 1, 2, ..."""
    groups: dict[Expr, Expr] = {}
    for term in Add.make_args(expand(together(phi - g).as_numer_denom()[0])):
        c, factor = term.as_independent(t, as_Add=False)
        groups[factor] = groups.get(factor, S.Zero) + c
    if not any(factor.has(*rest) for factor in groups):
        # the coefficients decide
        return _eliminated([e for e in groups.values() if e != 0], list(rest))
    attempts: list[Callable[[], list[dict]]] = []
    wilds = {u: Wild(str(u), exclude=[t]) for u in rest}

    def matched() -> list[dict]:
        found = phi.match(g.xreplace(wilds))
        return [{u: found[w] for u, w in wilds.items() if w in found}] if found else []

    attempts.append(matched)
    if rest and not _growths_differ(phi, g, t):
        points = [(phi - g).subs(t, k + 1) for k in range(len(rest))]
        attempts.append(lambda: solve(points, rest, dict=True))
    for attempt in attempts:
        try:
            if solutions := attempt():
                return solutions
        except NotImplementedError:
            continue
    return []


def _table_parameters(phi: Expr, f: Expr, unknowns: Sequence[Symbol], t: Symbol) -> list[dict]:
    """The values of the unknowns with f = phi for all t: an exponent
    parameter (m) from the exponents of phi, the others by _by_coefficients;
    [] if the shapes differ."""
    template = _shape(f, t, unknowns)
    fixed = {k for k in template if "any" not in k}
    given = _shape(phi, t, [])
    if (fixed != given) if fixed == template else not fixed <= given:
        return []
    exponent = [u for u in unknowns if any(u in k.free_symbols for k in _exponents(f, t))]
    choices: list[dict] = [{}]
    if exponent:
        choices = [{exponent[0]: k} for k in _exponents(phi, t)]
    found = []
    for choice in choices:
        rest = [u for u in unknowns if u not in choice]
        for solution in _by_coefficients(phi, f.subs(choice), rest, t):
            values = {**choice, **solution}
            if set(values) >= set(unknowns) and _vanishes([phi, -f.subs(values)]):
                found.append(values)
    return found


def abel_table_curves(phi: Expr, t: Symbol, constant: Symbol) -> Iterator[Curve]:
    """Candidate solution curves (tau, X, W) of the canonical Abel equation
    w w' - w = phi(t) from the handbook's table (abel_table); the caller
    checks them (curve_satisfies): signs and branches are tried, not
    decided.

    >>> from sympy import symbols
    >>> t, c = symbols("t C1")
    >>> next(abel_table_curves(-2 / t**2 / 3, t, c), None) is not None
    True
    """
    seen = set()
    for index, entry in enumerate(TABLE):
        fresh = _fresh_names(index)
        matches = []
        for sign in (1, -1):
            f = entry.f.xreplace(fresh).subs({table.s: sign, table.x: t})
            parameters = [fresh[p] for p in entry.parameters]
            matches += [(sign, v) for v in _table_parameters(phi, f, parameters, t)]
        if not matches:
            continue
        for a, X, Y, relation in _parametrizations(index):
            for curve in _entry_curves(fresh, matches, constant, (a, X, Y, relation)):
                if curve[1:] not in seen:
                    seen.add(curve[1:])
                    yield curve


_TAU = Dummy("tau")


@cache
def _fresh_names(index: int) -> dict[Symbol, Dummy]:
    """The names of table entry index (A, a, ...) as dummies: they may be
    names of the equation."""
    entry = TABLE[index]
    return {p: Dummy(str(p)) for p in {*entry.parameters, table.a}}


@cache
def _parametrizations(index: int) -> list[tuple[Symbol, Expr, Expr, Expr | None]]:
    """(a, X, Y, relation) of table entry index as written and, where the
    relation holds a, with a = b**2: A = -sqrt(a) fixes the sign of sqrt(a) =
    b, not a."""
    entry, fresh = TABLE[index], _fresh_names(index)
    a = fresh[table.a]
    X, Y = (e.xreplace(fresh).xreplace({table.tau: _TAU}) for e in (entry.X, entry.Y))
    relation = None if entry.relation is None else entry.relation.xreplace(fresh)
    result = [(a, X, Y, relation)]
    if relation is not None and relation.has(a):
        b = Dummy("b")
        result.append((b, *(powdenest(e.subs(a, b**2), force=True) for e in (X, Y, relation))))
    return result


def _entry_curves(
    fresh: dict[Symbol, Dummy],
    matches: list[tuple[int, dict]],
    constant: Symbol,
    parametrization: tuple[Symbol, Expr, Expr, Expr | None],
) -> list[Curve]:
    """The candidate curves of one entry with its matched parameters (sign,
    values) in one parametrization (a, or b with a = b**2)."""
    a, X, Y, relation = parametrization
    curves: list[Curve] = []
    for sign, values in matches:
        choices = [values]
        if relation is not None and fresh[table.a] not in values:
            try:
                choices = [
                    {**values, a: root}
                    for root in solve(relation.subs({table.s: sign, **values}), a)
                ]
            except NotImplementedError:
                continue
        for choice in choices:
            substitution = {table.s: sign, table.C: constant, **choice}
            curves.append((_TAU, X.subs(substitution), Y.subs(substitution)))
    return curves


def _exponential_form(G: Expr, x: Symbol) -> tuple[Expr, Expr, Expr, Expr] | None:
    """k, c1, c0, c_1 with G = c1 exp(k x) + c0 + c_1 exp(-k x), c1 != 0 (cosh,
    sin and the like rewritten in exp); None if G is not of that form.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _exponential_form(2 * a * sinh(x), x)
    (1, a, 0, -a)
    """
    parts: dict[Expr, Expr] = {}
    for term in Add.make_args(expand(G.rewrite(exp))):
        factors = Mul.make_args(term)
        exponent = Add(*(f.args[0] for f in factors if isinstance(f, exp)))
        c = Mul(*(f for f in factors if not isinstance(f, exp)))
        m = cancel(exponent / x)
        if c.has(x) or m.has(x):
            return None
        parts[m] = parts.get(m, S.Zero) + c
    exponents = [m for m, c in parts.items() if m != 0 and c != 0]
    if not exponents or any(m not in (exponents[0], -exponents[0]) for m in exponents):
        return None
    k = exponents[0]
    return k, parts[k], parts.get(S.Zero, S.Zero), parts.get(-k, S.Zero)


def abel_exchanged_curve(
    coefficients: tuple[Expr, Expr, Expr, Expr],
    x: Symbol,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Curve | None:
    """A solution curve (u, x, y) of (y + g) y' = f1 y + f0 with z = y + g, z
    z' = F1 z + c and c constant (handbook 1.3.2.9-12): u = z - G, G = int F1
    dx, gives dx/du = (u + G(x))/c. If G = c1 exp(k x) + c0 + c_1 exp(-k x),
    v = exp(k x) solves the Riccati equation v' = P v**2 + Q v + R, P = k
    c1/c, Q = k (u + c0)/c, R = k c_1/c, and v = -U'/(P U) with U'' - Q U' + P
    R U = 0 (linear_solution). None if the equation is of another form or U
    is not found. The caller checks the curve.

    >>> from sympy import symbols, integrate
    >>> x, c = symbols("x C1")
    >>> abel_exchanged_curve((S.Zero, S.Zero, exp(x), S.One), x, c, integrate) is not None
    True
    """
    g, f2, f1, f0 = coefficients
    if not _vanishes([f2]):
        return None
    c = _constant_value(f0 - f1 * g, x)
    if c is None or c == 0:
        return None
    G = quadrature(f1 + g.diff(x), x)
    form = _exponential_form(G, x)
    if form is None:
        return None
    k, c1, c0, c_1 = form
    u, one = Dummy("u"), Dummy("one")
    U = Function("U")(u)  # pylint: disable=not-callable
    P, Q, R = k * c1 / c, k * (u + c0) / c, k * c_1 / c
    solution = linear_solution([P * R, -Q], S.Zero, u, U, (one, constant), quadrature)
    if solution is None:
        return None
    Us = solution.rhs.subs(one, 1)
    X = log(-Us.diff(u) / (P * Us)) / k
    return u, X, u + (G - g).subs(x, X)


def abel_second_curves(
    coefficients: tuple[Expr, Expr, Expr, Expr],
    x: Symbol,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Iterator[Curve]:
    """Candidate solution curves (tau, x, y) of (y + g) y' = f2 y**2 + f1 y +
    f0 from the table of canonical forms (abel_table_curves): z = y + g = E w,
    xi = int F1/E dx (abel_second_solution) give w w' - w = Phi(xi), Phi =
    F0/(E F1) in xi where xi(x) can be inverted; the curves are mapped back.
    First abel_exchanged_curve. The caller checks them.

    >>> from sympy import symbols, integrate
    >>> x, c = symbols("x C1")
    >>> next(
    ...     abel_second_curves((S.Zero, S.Zero, S.One, -2 / x**2 / 3), x, c, integrate), None
    ... ) is not None
    True
    """
    g, f2, f1, f0 = coefficients
    F1 = f1 - 2 * f2 * g + g.diff(x)
    F0 = f2 * g**2 - f1 * g + f0
    if _vanishes([F1]):
        return
    if (curve := abel_exchanged_curve(coefficients, x, constant, quadrature)) is not None:
        yield curve
    E = _exp_integral(f2, x, quadrature)
    xi = quadrature(_simplified(F1 / E), x)
    if xi.has(Integral):
        return
    t = Dummy("t")
    inverses = [S(t)] if xi == x else solve(xi - t, x)
    for inverse in inverses:
        phi = _simplified(F0 / (E * F1)).subs(x, inverse)
        if phi.has(x):
            continue
        # xi + beta for its free constant: (2 a xi + b**2)**(-1/2) is A xi**(-1/2)
        for shift in [S.Zero, *_linear_shifts(phi, t)]:
            for shifted in _expanded_forms(phi.subs(t, t - shift), shift == 0):
                for tau, X, W in abel_table_curves(shifted, t, constant):
                    at = inverse.subs(t, X - shift)
                    yield tau, at, (E * W - g).subs(x, at)


def _expanded_forms(phi: Expr, plain: bool) -> list[Expr]:
    """phi expanded for the table: simplify writes one fraction, x**(3/2)/sqrt(x)
    and so on (plain); and with the powers of products split, sqrt(2 a t) as
    sqrt(2) sqrt(a) sqrt(t), which needs no assumptions as the caller checks
    the curves."""
    expanded = expand(powsimp(phi))
    forced = expand(expand_power_base(expanded, force=True))
    if not plain:
        return [forced]
    return [expanded] if forced == expanded else [expanded, forced]


def _linear_shifts(phi: Expr, t: Symbol) -> list[Expr]:
    """beta for the bases p t + q of the fractional powers in phi, beta =
    q/p: phi(t - beta) has the power of p t instead.

    >>> from sympy import symbols
    >>> a, b, t = symbols("a b t")
    >>> _linear_shifts(1 / sqrt(2 * a * t + b**2), t)
    [b**2/(2*a)]
    """
    shifts = []
    for power in phi.atoms(Pow):
        base = power.base
        if power.exp.is_Integer or not base.has(t):
            continue
        if not base.is_polynomial(t) or Poly(base, t).degree() != 1:
            continue
        p, q = Poly(base, t).all_coeffs()
        if q != 0 and (shift := cancel(q / p)) not in shifts:
            shifts.append(shift)
    return shifts
