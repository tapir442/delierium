"""Integrals of hyperexponential functions f = exp(int r dx), r rational in x
(powers, exponentials of rational functions and their products), as they occur
in the reduction of order of linear ODEs with rational coefficients (#276).

* logarithmic_derivative: r = f'/f if f has such a form
* hyperexponential_integral: int f dx = G f with G rational, where such a G
  exists: G' + r G = 1, the poles of G from the residues of r, its numerator
  from a linear system. By Liouville's theorem every elementary integral of an
  f that is not algebraic is of this form
* rational_integral: partial fractions with symbolic quadratic denominators, by
  log and atan
"""

from sympy import (
    Add,
    Dummy,
    Expr,
    Mul,
    Poly,
    Pow,
    S,
    Symbol,
    apart,
    atan,
    cancel,
    exp,
    factor,
    factor_list,
    linsolve,
    log,
    powsimp,
    sqrt,
    symbols,
    together,
)
from sympy.polys.polyerrors import BasePolynomialError, PolificationFailed

__all__ = [
    "hard_denominator",
    "hyperexponential_integral",
    "logarithmic_derivative",
    "parametric_denominator",
    "rational_integral",
]

# the numerator of a rational factor G: linear systems of this size at most
_MAX_DEGREE = 40


def logarithmic_derivative(f: Expr, x: Symbol) -> Expr | None:
    """f'/f for a product f of rational functions, their powers with constant
    exponents and exponentials with a rational derivative of the exponent;
    None for others (also where f'/f is rational only after simplification:
    that may not end for nested roots, PZ 1.6.2.8).

    >>> from sympy import exp, sin, symbols
    >>> x, a = symbols("x a")
    >>> logarithmic_derivative(x**a * exp(x**2), x)
    (a + 2*x**2)/x
    >>> logarithmic_derivative(sin(x), x)
    """
    terms = [_logarithmic_term(g, x) for g in Mul.make_args(f)]
    if f == 0 or None in terms:
        return None
    try:
        return cancel(together(Add(*terms)))
    except BasePolynomialError:
        return None


def _logarithmic_term(g: Expr, x: Symbol) -> Expr | None:
    """logarithmic_derivative of one factor, not cancelled.

    >>> from sympy import exp, sqrt, symbols
    >>> x, a = symbols("x a")
    >>> _logarithmic_term(sqrt(x**a), x), _logarithmic_term(exp(exp(x)), x)
    (a/(2*x), None)
    """
    if g.is_rational_function(x):
        return g.diff(x) / g
    if isinstance(g, exp):
        slope = g.args[0].diff(x)
        return slope if slope.is_rational_function(x) else None
    if g.is_Pow and not g.exp.has(x):
        inner = [_logarithmic_term(h, x) for h in Mul.make_args(g.base)]
        return None if None in inner else g.exp * Add(*inner)
    return None


def _degrees(denominator: Expr, x: Symbol) -> list[tuple[Expr, int, int]]:
    """The irreducible factors of a polynomial in x with their degrees and
    multiplicities.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _degrees(x**2 * (x**2 + a), x)
    [(x, 1, 2), (a + x**2, 2, 1)]
    """
    if not denominator.has(x):
        return []
    factors = [(f, Poly(f, x).degree(), k) for f, k in factor_list(denominator)[1]]
    return [t for t in factors if t[1] > 0]


def hyperexponential_integral(f: Expr, r: Expr, x: Symbol) -> Expr | None:
    """int f dx = G f, r = f'/f and G rational in x; None if there is no such
    G. The denominator D of G comes from the poles (_denominator), its
    numerator N solves B N' + A N = B D, A/B = r - D'/D.

    >>> from sympy import exp, symbols
    >>> x, a = symbols("x a")
    >>> hyperexponential_integral(x**3 * exp(x**2), 3 / x + 2 * x, x)
    (x - 1)*(x + 1)*exp(x**2)/2
    >>> hyperexponential_integral(exp(x**2), 2 * x, x)
    >>> hyperexponential_integral((x**2 + a) ** -2 * x, 1 / x - 4 * x / (x**2 + a), x)
    -1/(2*(a + x**2))
    """
    try:
        D = _denominator(r, x)
        A, B = (Poly(e, x) for e in cancel(r - D.diff(x) / D).as_numer_denom())
        N = _polynomial_solution(A, B, B * Poly(D, x), x)
    except BasePolynomialError:
        return None
    return None if N is None else powsimp(factor(N / D) * f)


def _denominator(r: Expr, x: Symbol) -> Expr:
    """The denominator of the rational solutions G of G' + r G = 1: G has a
    pole of order k where r has a simple pole with the residue k = 1, 2, ...;
    the residues at the roots of an irreducible factor q of the denominator d q
    of r are n/(d q') modulo q.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _denominator(2 / x + 6 * x / (x**2 + a) + a / (x - 1), x)
    x**2*(a + x**2)**3
    """
    numerator, denominator = cancel(r).as_numer_denom()
    result = S.One
    for q, _, k in _degrees(denominator, x):
        if k > 1:
            continue
        Q = Poly(q, x)
        n = Poly(numerator, x).rem(Q)
        d = (Poly(cancel(denominator / q), x) * Q.diff(x)).rem(Q)
        residue = cancel(n.LC() / d.LC())
        if residue.is_Integer and residue > 0 and _vanishes(n - d * residue):
            result *= q**residue
    return result


def _vanishes(p: Poly) -> bool:
    """Whether all coefficients of p cancel to 0.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _vanishes(Poly(x * ((a + 1) ** 2 - a**2 - 2 * a - 1), x))
    True
    """
    return all(cancel(c) == 0 for c in p.all_coeffs())


def _polynomial_solution(A: Poly, B: Poly, C: Poly, x: Symbol) -> Expr | None:
    """A polynomial N with B N' + A N = C, or None (also for a degree >
    _MAX_DEGREE). Its degree from the leading terms: m + max(deg B - 1, deg A) =
    deg C, unless they cancel (deg A = deg B - 1 and m = -lc(A)/lc(B)).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _polynomial_solution(*(Poly(p, x) for p in (2 * x, 1, 2 * x**3)), x)
    x**2 - 1
    """
    degree = C.degree() - max(B.degree() - 1, A.degree())
    if A.degree() == B.degree() - 1:
        m = cancel(-A.LC() / B.LC())
        if m.is_Integer:
            degree = max(degree, int(m))
    if not 0 <= degree <= _MAX_DEGREE:
        return None
    c = symbols(f"c:{degree + 1}", cls=Dummy)
    N = Poly(c[::-1], x)
    equations = (B * N.diff(x) + A * N - C).all_coeffs()
    solutions = linsolve(equations, c)
    if not solutions:
        return None
    ((*values,),) = solutions
    # a free coefficient belongs to a solution of the homogeneous equation
    free = dict.fromkeys(c, S.Zero)
    return Add(*(v.xreplace(free) * x**k for k, v in enumerate(values)))


def hard_denominator(g: Expr, t: Symbol) -> bool:
    """Whether the denominator of the rational function g of t has an
    irreducible factor with parameters of degree >= 3 in t, or of degree 2
    with three or more parameters: integrate's logarithmic part works on
    subresultants with symbolic coefficients then, which may exhaust the
    memory (ODEBench 14, 15, 18).

    >>> from sympy import sqrt, symbols
    >>> t, a, b, c = symbols("t a b c")
    >>> [hard_denominator(1 / q, t) for q in (t**3 + a * t + 1, a * t**2 + b * t + c)]
    [True, True]
    >>> [hard_denominator(1 / q, t) for q in (t**3 + t + 1, t**2 + a, a * t**2 + b)]
    [False, False, False]
    >>> hard_denominator(1 / (sqrt(a) * t**2), t)
    False
    """
    denominator = cancel(g).as_numer_denom()[1]
    if not denominator.has(t):
        # factor_list fails on a constant (PZ 1.4.5.16)
        return False
    try:
        factors = factor_list(denominator)[1]
    except PolificationFailed:
        # sqrt(x)*t**2 (PZ 2.6.3.55)
        factors = [(f.as_expr(), k) for f, k in factor_list(Poly(denominator, t))[1]]
    for f, _ in factors:
        degree, parameters = Poly(f, t).degree(), len(f.free_symbols - {t})
        if parameters and (degree >= 3 or (degree == 2 and parameters >= 3)):
            return True
    return False


def parametric_denominator(g: Expr, t: Symbol) -> bool:
    """Whether the denominator of the rational function g of t has a factor
    other than t with parameters.

    >>> from sympy import symbols
    >>> t, a = symbols("t a")
    >>> [parametric_denominator(g, t) for g in (1 / (t - a), a / t, 1 / (a * t**2 + a))]
    [True, False, False]
    """
    factors = _degrees(cancel(g).as_numer_denom()[1], t)
    return any(f.free_symbols != {t} for f, _, _ in factors)


def rational_integral(f: Expr, x: Symbol) -> Expr | None:
    """int f dx for f rational in x with a denominator of linear factors and
    simple quadratic ones; None for others.

    >>> from sympy import symbols
    >>> x, a, b, c = symbols("x a b c")
    >>> rational_integral(1 / (a * x**2 + b * x + c), x)
    2*atan((2*a*x + b)/sqrt(4*a*c - b**2))/sqrt(4*a*c - b**2)
    >>> rational_integral(1 / (x**3 + a), x)
    """
    try:
        numerator, denominator = cancel(f).as_numer_denom()
        factors = _degrees(denominator, x)
        if any(degree > 2 or (degree == 2 and k > 1) for _, degree, k in factors):
            return None
        # apart does not split with roots of parameters (PZ 2.1.2.233)
        roots = {c: Dummy() for c in numerator.atoms(Pow) if not (c.exp.is_Integer or c.has(x))}
        fractions = Add.make_args(apart(numerator.xreplace(roots) / denominator, x))
        parts = [_partial_fraction_integral(p, x) for p in fractions]
    except (BasePolynomialError, NotImplementedError):
        return None
    if None in parts:
        return None
    return Add(*parts).xreplace({d: c for c, d in roots.items()})


def _partial_fraction_integral(p: Expr, x: Symbol) -> Expr | None:
    """int p dx for a partial fraction p: a polynomial, or over a power of a
    linear or over a quadratic polynomial.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> _partial_fraction_integral(a / (2 * x + 1), x)
    a*log(2*x + 1)/2
    """
    numerator, denominator = together(p).as_numer_denom()
    if not denominator.has(x):
        return Poly(numerator, x).integrate().as_expr() / denominator
    factors = _degrees(denominator, x)
    if len(factors) != 1:
        # apart does not split every denominator with parameters (PZ 2.8.3.5)
        return None
    ((q, degree, k),) = factors
    scale = cancel(denominator / q**k)
    if degree == 1:
        slope = q.diff(x)
        F = log(q) if k == 1 else q ** (1 - k) / (1 - k)
        return cancel(numerator / (scale * slope)) * F
    a, b, c = Poly(q, x).all_coeffs()
    alpha, beta = (Poly(numerator, x).coeff_monomial(m) for m in (x, 1))
    s = sqrt(4 * a * c - b**2)
    return (
        cancel(alpha / (2 * a * scale)) * log(q)
        + cancel((2 * a * beta - alpha * b) / (a * scale)) * atan((2 * a * x + b) / s) / s
    )
