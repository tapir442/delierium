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
"""

import random
from collections.abc import Callable, Sequence

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Mul,
    Poly,
    PolynomialError,
    Rational,
    S,
    Symbol,
    cancel,
    exp,
    expand,
    powdenest,
    powsimp,
    simplify,
    solve,
    sqrt,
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
    # term by term: -2/x has an integral where the sum has none
    terms = Add.make_args(expand(simplify(2 * P * y0 + Q)))
    exponent = expand(Add(*(quadrature(term, x) for term in terms)))
    # exp of each term: exp(m log(x)) = x**m, which integrate needs in P mu
    mu = Mul(*(powdenest(exp(term)) for term in Add.make_args(exponent)))
    return Eq(y, y0 + mu / (constant - quadrature(simplify(P * mu), x)))
