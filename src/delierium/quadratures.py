"""int f dt for the quadratures of integration.py: which methods of integrate
are safe for f, wrong antiderivatives rejected (#43, #130, #218)."""

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Integral,
    Piecewise,
    Pow,
    S,
    Symbol,
    atan,
    degree,
    exp,
    expand,
    integrate,
    log,
    lowergamma,
    simplify,
    uppergamma,
)
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import (
    InverseTrigonometricFunction,
    TrigonometricFunction,
)
from sympy.functions.special.bessel import BesselBase
from sympy.functions.special.hyper import TupleParametersBase

from delierium.antiderivatives import differentiates_to, root_of_symbolic_power
from delierium.hyperexponential import (
    hard_denominator,
    hyperexponential_integral,
    logarithmic_derivative,
    rational_integral,
)

# integrands small enough for all of integrate's methods, and too large
# for any (they may not end)
_SMALL = 30
_LARGE = 80


def _quadrature(f: Expr, t: Symbol, upper: Expr) -> Expr:
    """int f dt at t = upper; an unevaluated integral if integrate fails.
    Rational functions by integrate, others by its manual and its risch
    method, all its methods only for small integrands, none for large ones
    and none for integrands holding an unevaluated integral, a Bessel or a
    hypergeometric function (they may not end).

    >>> from sympy import symbols
    >>> r, x = symbols("r x")
    >>> _quadrature(1 / r, r, x**2)
    log(x**2)
    """
    local = Dummy(str(t), positive=True)
    g = f.subs(t, local)
    if (F := _direct_integral(g, local)) is not None:
        return F.subs(local, upper)
    for options, integrand in _attempts(g, local):
        try:
            F = _generic(integrate(integrand, local, **options))
        except (NotImplementedError, TypeError, AttributeError, RecursionError):
            # TypeError: integrate compares None with 0 on some integrands (CRC 3, 8.2.2, L3;8 III);
            # AttributeError: a lazy exception message of SymPy (PZ 3.1.2.152);
            # RecursionError: the manual method on tanh (PZ 3.1.4.61)
            continue
        # integrate's manual method may return nan, or a wrong antiderivative
        if F.has(Integral, S.NaN, S.ComplexInfinity):
            continue
        if differentiates_to(F, integrand, local):
            return F.subs(local, upper)
    rho = Dummy("rho")
    return Integral(f.subs(t, rho), (rho, upper))


def _direct_integral(g: Expr, t: Symbol) -> Expr | None:
    """int g dt without integrate: a rational function with a denominator
    where integrate is slow, or a hyperexponential function.

    >>> from sympy import exp, symbols
    >>> t, a = symbols("t a")
    >>> _direct_integral(t**a * (a + 1 + t) * exp(t), t)
    t**(a + 1)*exp(t)
    >>> _direct_integral(exp(t**2), t)
    """
    if g.is_rational_function(t):
        return rational_integral(g, t) if hard_denominator(g, t) else None
    r = logarithmic_derivative(g, t)
    return None if r is None else hyperexponential_integral(g, r, t)


def _attempts(g: Expr, t: Symbol) -> list[tuple[dict[str, bool], Expr]]:
    """The options of integrate to try on g, with the integrand for each."""
    if g.has(Integral, BesselBase, TupleParametersBase):
        # an integral that failed inside: integrate may not end (#218); Bessel and
        # hypergeometric solutions: its parts rule compares with equals at random
        # points and may not end (PZ 3.1.2.86, about one run in seven)
        return []
    if g.is_rational_function(t):
        return [] if hard_denominator(g, t) else [({}, g)]
    r = logarithmic_derivative(g, t)
    if r is not None and (g.count_ops() > _LARGE or hard_denominator(r, t) or g.has(atan)):
        # not elementary (_direct_integral); exp(atan(t)): risch may not end (PZ 2.1.2.170)
        return []
    if (g := simplify(g)).count_ops() > _LARGE or _circular_root_with_exp(g, t):
        return []
    mixed = _mixed_exponent(g, t)
    attempts: list[tuple[dict[str, bool], Expr]] = [({"risch": True}, g)]
    if not mixed:
        attempts.insert(0, ({"manual": True}, g))
    # all methods together may not end for a symbolic power (PZ 3.1.2.144, 2.1.8.65)
    # or an incomplete gamma function (2.1.8.57); manual finds the easy integrals
    symbolic = (
        mixed
        or _symbolic_exponent(g, t)
        or g.has(lowergamma, uppergamma)
        or _transcendental_exponent(g, t)
    )
    if symbolic or g.count_ops() > _SMALL or root_of_symbolic_power(g, t):
        return attempts
    return [*attempts, ({}, g)]


def _symbolic_exponent(g: Expr, t: Symbol) -> bool:
    """Whether g has a power of a function of t with an exponent that is not
    a number.

    >>> from sympy import exp, symbols
    >>> t, a = symbols("t a")
    >>> _symbolic_exponent((a * t + 1) ** a * exp(t), t), _symbolic_exponent(t**3 * exp(a * t), t)
    (True, False)
    """
    return any(p.base.has(t) and p.exp.free_symbols for p in g.atoms(Pow))


def _mixed_exponent(g: Expr, t: Symbol) -> bool:
    """Whether g has an exponent with a product of t and a log or an inverse
    trigonometric function, exp(t asin(t)) or t**(a t): integrate's manual
    method may not end (PZ 2.1.5.15, 2.1.7.8).

    >>> from sympy import asin, exp, log, symbols
    >>> t, a = symbols("t a")
    >>> [_mixed_exponent(e, t) for e in (exp(t * asin(t)), t ** (a * t), exp(a * asin(t)), t**a)]
    [True, True, False, False]
    """
    if any(p.base.has(t) and p.exp.has(t) for p in g.atoms(Pow)):
        return True
    return any(
        term.atoms(log, InverseTrigonometricFunction) and not term.as_independent(t)[1].is_Function
        for e in g.atoms(exp)
        for term in Add.make_args(expand(e.exp))
    )


def _transcendental_exponent(g: Expr, t: Symbol) -> bool:
    """Whether g has an exponential of a log or of an inverse trigonometric
    function, exp(t log(t)) (PZ 2.1.5.15, 2.1.7.1).

    >>> from sympy import asin, exp, log, sin, symbols
    >>> t = symbols("t")
    >>> [_transcendental_exponent(exp(e), t) for e in (t * log(t), asin(t), sin(t), t**2)]
    [True, True, False, False]
    """
    inner = (e.exp.atoms(log, InverseTrigonometricFunction) for e in g.atoms(exp))
    return any(f.has(t) for functions in inner for f in functions)


def _circular_root_with_exp(g: Expr, t: Symbol) -> bool:
    """Whether g has a root of a trigonometric or hyperbolic function and an
    exponential, exp(-a t) (tanh(l t) - 1)**(3/2): integrate may not end
    (PZ 3.1.4.98, 3.1.6.127).

    >>> from sympy import exp, sqrt, symbols, tan
    >>> t, a = symbols("t a")
    >>> [_circular_root_with_exp(e * exp(a * t), t) for e in (sqrt(tan(t)), tan(t), sqrt(t))]
    [True, False, False]
    """
    return any(e.exp.has(t) for e in g.atoms(exp)) and any(
        not p.exp.is_integer
        and any(f.has(t) for f in p.base.atoms(TrigonometricFunction, HyperbolicFunction))
        for p in g.atoms(Pow)
    )


def _generic(e: Expr) -> Expr:
    """e with every Piecewise replaced by its first case that is not an
    equation: integrate puts the special values first (c = 0), dsolve the
    generic case (c != 0).

    >>> from sympy import Eq, Ne, Piecewise, log, symbols
    >>> x, c = symbols("x c")
    >>> _generic(Piecewise((log(x), Eq(c, 0)), (x**c / c, True)))
    x**c/c
    >>> _generic(Piecewise((x / c, Ne(c, 0)), (x, True)))
    x/c
    """

    def case(piecewise: Piecewise) -> Expr:
        for piece in piecewise.args:
            if not piece.cond.atoms(Eq):
                return piece.expr
        return piecewise.args[-1].expr

    return e.replace(lambda a: isinstance(a, Piecewise), case)


def _last_quadrature(f: Expr, t: Symbol) -> Expr:
    """_quadrature, but an unevaluated integral for a root of anything but a
    polynomial of degree <= 2: elementary only by chance, and integrate may
    not end (PZ 3.3.1.2).

    >>> from sympy import sqrt, symbols
    >>> t, n = symbols("t n", positive=True)
    >>> _last_quadrature(1 / sqrt(t), t), _last_quadrature(1 / sqrt(t**n + 1), t).func
    (2*sqrt(t), <class 'sympy.integrals.integrals.Integral'>)
    """
    roots = [p.base for p in f.atoms(Pow) if p.has(t) and not p.exp.is_integer]
    if all(b.is_polynomial(t) and degree(b, t) <= 2 for b in roots):
        return _quadrature(f, t, t)
    rho = Dummy("rho")
    return Integral(f.subs(t, rho), (rho, t))
