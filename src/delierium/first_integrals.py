"""First integrals F(x, y, ..., y^(n-1)) = C of ODEs E = 0 of order n >= 3 by
an integrating factor h(x) m(y, y', ...) (Polyanin-Zaitsev 3.4, 3.5, 4.2, #276).

L = m E is a total derivative after multiplication by h(x) if Euler's operator
vanishes on h L:

    sum_k (-D)^k (h dL/dy^(k)) = sum_j h^(j) c_j = 0,
    c_j = sum_(k >= j) (-1)^k binomial(k, j) D^(k-j) dL/dy^(k),

for all values of x, y, y', ... Whether there is such an h is a question of
the rank of the c_j at random points; h is then sought from the shortest
equation for it. m runs through a few monomials.
"""

import random
from collections.abc import Callable, Iterator, Sequence
from itertools import count, pairwise
from math import comb
from typing import Any

import numpy as np
from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Lambda,
    Poly,
    Rational,
    S,
    Symbol,
    cancel,
    exp,
    expand,
    factor_terms,
    fraction,
    lambdify,
    powsimp,
    sqrt,
)
from sympy.core.function import AppliedUndef

from delierium.kernel_factors import _vanishes
from delierium.ode_classes import characteristic_basis
from delierium.reduced_curves import _concrete
from delierium.remaining_equations import _antiderivative, _without

type Quadrature = Callable[[Expr, Symbol], Expr]


def _normal_integrals(e: Expr, depth: int = 0) -> Expr:
    """e with its integrals term by term, without constant factors, a double
    integral as an integral of an integral, and the same names for the
    variables of integration: equal ones are the same expression.

    >>> from sympy import Function, symbols
    >>> x, r, s, t = symbols("x r s t")
    >>> f = Function("f")
    >>> nested = Integral(-Integral(f(r), (r, s)), (s, x))
    >>> _normal_integrals(nested) + _normal_integrals(Integral(f(s), (s, t), (t, x)))
    0
    """
    if not e.has(Integral):
        return e
    if not isinstance(e, Integral):
        return e.func(*(_normal_integrals(a, depth) for a in e.args))
    *inner, (variable, *bounds) = e.limits
    name = Symbol(f"_r{depth}", positive=True)
    integrand = Integral(e.function, *inner) if inner else e.function
    terms = Add.make_args(
        expand(_normal_integrals(integrand.xreplace({variable: name}), depth + 1))
    )
    parts = [term.as_independent(name, as_Add=False) for term in terms]
    return Add(*(factor * Integral(rest, (name, *bounds)) for factor, rest in parts))


def _values(terms: Sequence[Expr]) -> list[Expr]:
    """The terms with polynomials for arbitrary functions (_concrete) and a
    symbol for each unevaluated integral: as an antiderivative it has any
    value at one point, and numeric integration takes long.

    >>> from sympy import Function, symbols
    >>> x, r, s = symbols("x r s", positive=True)
    >>> f = Function("f")
    >>> first, second = _values([Integral(f(r), (r, x)), Integral(-f(s), (s, x))])
    >>> first + second, first.is_Symbol
    (0, True)
    """
    names: dict[Expr, Dummy] = {}

    def named(e: Expr) -> Expr:
        if isinstance(e, Integral):
            return names.setdefault(e, Dummy(f"I{len(names)}", positive=True))
        return e.func(*map(named, e.args)) if e.has(Integral) else e

    return _concrete([named(_normal_integrals(e)) for e in terms])


def _total(e: Expr, x: Symbol, jet: Sequence[Symbol]) -> Expr:
    """The total derivative of e(x, y, y', ...), jet = y, y', ...

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q")
    >>> _total(x * y * p, x, (y, p, q))
    p**2*x + p*y + q*x*y
    """
    return expand(e.diff(x) + Add(*(e.diff(v) * slope for v, slope in pairwise(jet))))


def _euler_terms(L: Expr, x: Symbol, jet: Sequence[Symbol], order: int) -> list[Expr]:
    """c_0, ..., c_n of the module's docstring for L of order n, in the jet up
    to y^(2 n).

    >>> from sympy import symbols
    >>> x, y, p, q, r = symbols("x y p q r")
    >>> _euler_terms(p + x * y, x, (y, p, q, r), 1)
    [x, -1]
    """
    terms = [S.Zero] * (order + 1)
    for k in range(order + 1):
        derivative = L.diff(jet[k])
        for i in range(k + 1):
            terms[k - i] += (-1) ** k * comb(k, i) * derivative
            if i < k:
                # not expanded: long for (a y**2 + b y + c)**(-5/4)
                slopes = (derivative.diff(v) * slope for v, slope in pairwise(jet))
                derivative = derivative.diff(x) + Add(*slopes)
    return terms


def _constant_quotient(a: Expr, b: Expr, jet: Sequence[Symbol]) -> bool:
    """a/b does not depend on y, y', ...: the same value at a few random
    points; False if there is none.

    >>> from sympy import symbols
    >>> x, y, p = symbols("x y p", positive=True)
    >>> _constant_quotient(x * y * p, y * p, (y, p)), _constant_quotient(x * y, p, (y, p))
    (True, False)
    """
    rng = random.Random(7)
    a, b = _values([a.doit(), b.doit()])
    others = sorted((a.free_symbols | b.free_symbols) - {*jet}, key=str)
    fixed = {v: Rational(rng.randint(31, 169), 100) for v in others}
    quotient = (a / b).subs(fixed)
    found = []
    for _ in range(3):
        value = quotient.subs({v: Rational(rng.randint(31, 169), 100) for v in jet}).evalf(20)
        if not value.is_finite or value.free_symbols:
            return False
        found.append(value)
    return all(abs(value - found[0]) <= 1e-12 * abs(found[0]) for value in found)


def _may_be_exact(L: Expr, x: Symbol, jet: Sequence[Symbol]) -> bool:
    """A quick necessary condition, before Euler's operator: L = A y^(n) + B
    with A = dF/dz for z = y^(n-1), so d2B/dz2 = D dA/dz + 2 dA/dy^(n-2) +
    (h'/h) dA/dz without the part of D with y^(n), h'/h a function of x.

    >>> from sympy import symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> jet = (y, p, q, r)
    >>> _may_be_exact(y * r - p * q, x, jet), _may_be_exact(r - q**2, x, jet)
    (True, False)
    >>> _may_be_exact(q * r - p, x, jet), _may_be_exact(q * r - q**3, x, jet)
    (True, False)
    """
    *lower, z, top = jet
    lead = L.diff(top)
    if lead.has(top):
        return False
    curvature = L.subs(top, 0).diff(z, 2) - 2 * lead.diff(lower[-1])
    bend = lead.diff(z)
    if bend != 0:
        curvature -= bend.diff(x) + Add(*(bend.diff(v) * s for v, s in pairwise((*lower, z))))
    if curvature == 0:
        return True
    if _vanishes(_values([a.doit() for a in Add.make_args(curvature)])):
        return True
    return bend != 0 and _constant_quotient(curvature, bend, (*lower, z))


def _solutions_for_h(terms: Sequence[Expr], x: Symbol, jet: Sequence[Symbol]) -> int:
    """The number of free values among h, h', ..., h^(n) with sum h^(j) c_j
    = 0 at one x for all y, y', ..., 0 if this needs h = 0; -1 if h = 1 will
    do. Arbitrary functions and parameters get values.

    >>> from sympy import symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> jet = (y, p, q, r)
    >>> _solutions_for_h([p, 2 * p, S.Zero], x, jet), _solutions_for_h([p, S.Zero], x, jet)
    (2, 0)
    >>> _solutions_for_h([S.Zero, p], x, jet)
    -1
    """
    rng = random.Random(5)
    concrete = _values(list(terms))
    others = sorted(set().union(*(c.free_symbols for c in concrete)) - {x, *jet}, key=str)
    point = {v: Rational(rng.randint(31, 169), 100) for v in (*others, x)}
    # mpmath: roots of negative values, integrals, special functions
    values = lambdify(jet, [c.subs(point) for c in concrete], "mpmath", cse=True)
    rows = []
    for _ in range(2 * len(terms) + 2):
        try:
            row = np.array([complex(v) for v in values(*(rng.uniform(0.4, 1.6) for _ in jet))])
        except (ArithmeticError, TypeError, ValueError, NameError):
            return 0
        size = np.abs(row).max()
        if not np.isfinite(size):
            return 0
        rows.append(row / size if size > 0 else row)
    matrix = np.array(rows)
    if np.abs(matrix[:, 0]).max() < 1e-9:
        return -1

    def rank(m: np.ndarray) -> int:
        return int((np.linalg.svd(m, compute_uv=False) > 1e-9).sum())

    full = rank(matrix)
    return len(terms) - full if rank(matrix[:, 1:]) == full else 0


def _factors_of_x(
    terms: Sequence[Expr], x: Symbol, jet: Sequence[Symbol], quadrature: Quadrature
) -> list[Expr]:
    """h(x) with sum h^(j) c_j = 0, from the coefficients of this equation as
    a polynomial in the derivatives of y: the one of least order in h with
    coefficients free of y, y', ..., of first order, with constant
    coefficients or of Euler's type.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> f = Function("f")
    >>> _factors_of_x([q * f(x), -q], x, (y, p, q), lambda e, v: e.integrate(v))
    [exp(Integral(f(x), x))]
    """
    names = [Dummy(f"h{j}") for j in range(len(terms))]
    condition = expand(Add(*(name * c for name, c in zip(names, terms, strict=True))))
    gens = [v for v in jet if condition.has(v) and condition.is_polynomial(v)]
    parts = Poly(condition, *gens).coeffs() if gens else [condition]
    equations = [[expand(part.coeff(name)) for name in names] for part in parts]
    for order in range(1, len(terms)):
        for c in equations:
            if c[0] == 0 or c[order] == 0 or any(rest != 0 for rest in c[order + 1 :]):
                continue
            ratios = [value / c[order] for value in c[:order]]
            if not all(_free_of(value, jet) for value in ratios):
                continue
            ratios = [cancel(_without(value, jet)) for value in ratios]
            if order == 1:
                return [powsimp(exp(-quadrature(ratios[0], x)))]
            return characteristic_basis(ratios, x) or []
    return []


def _free_of(e: Expr, variables: Sequence[Symbol]) -> bool:
    """e does not depend on the variables, checked at random points.

    >>> from sympy import symbols
    >>> x, y = symbols("x y", positive=True)
    >>> _free_of((x * y + y) / y, [y]), _free_of(x * y, [y])
    (True, False)
    """
    slopes = [s for v in variables if e.has(v) and (s := e.diff(v).doit()) != 0]
    return all(_vanishes(_values(list(Add.make_args(expand(s))))) for s in slopes)


def _dropped(e: Expr, v: Symbol) -> Expr | None:
    """e, known to be free of v if it is one, without v; None if it depends
    on v. The terms with v cancel or do not depend on v together.

    >>> from sympy import cos, sin, symbols, tan
    >>> x, y = symbols("x y", positive=True)
    >>> _dropped(x + tan(y) - sin(y) / cos(y), y), _dropped(x + y, y)
    (x, None)
    """
    if not e.has(v):
        return e
    rest, inside = e.as_independent(v, as_Add=True)
    if _vanishes(_values(list(Add.make_args(inside)))):
        return rest
    return rest + _without(inside, [v]) if _free_of(inside, [v]) else None


def _integral_of(L: Expr, x: Symbol, jet: Sequence[Symbol], quadrature: Quadrature) -> Expr | None:
    """F with D F = L: L is linear in its highest derivative y^(m), G = int
    (its coefficient) dy^(m-1), and L - D G is of lower order. None if that
    fails.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> f, integral = Function("f"), lambda e, v: e.integrate(v)
    >>> _integral_of(y * r - p * q - f(x) * p - y * f(x).diff(x), x, (y, p, q, r), integral)
    -p**2 + q*y - y*f(x)
    >>> _integral_of(q * p - y, x, (y, p, q, r), integral)
    """
    F, rest = S.Zero, expand(L)
    for m in range(len(jet) - 1, 0, -1):
        if not rest.has(jet[m]):
            continue
        slope = _dropped(expand(rest.diff(jet[m])), jet[m])
        if slope is None:
            return None
        if _vanishes(_values(Add.make_args(slope))):
            # zero, but not seen as such: exp(x**n x) and exp(x**(n + 1))
            rest = rest.subs(jet[m], 0)
            continue
        G = S.Zero
        for term in Add.make_args(slope):
            factor, inner = term.as_independent(jet[m - 1], as_Add=False)
            G += factor * _antiderivative(inner, jet[m - 1], quadrature)
        F += G
        left = _dropped(expand((rest - _total(G, x, jet)).doit()), jet[m])
        if left is None:
            return None
        rest = left
    at_x = _dropped(rest, jet[0])
    if at_x is None:
        return None
    return F + Add(*(_antiderivative(t, x, quadrature) for t in Add.make_args(at_x) if t != 0))


def _monomials(jet: Sequence[Symbol]) -> list[Expr]:
    """The factors m(y, y', ...) to try.

    >>> from sympy import symbols
    >>> _monomials(symbols("y p q r"))[:4]
    [1, 1/y, y**(-2), y**(-3)]
    """
    y, p, q = jet[:3]
    found = [S.One, 1 / y, y**-2, y**-3, y, 1 / sqrt(y), sqrt(y), y**2]
    found += [p, 1 / p, p**-2, 1 / (y * p), p / y**2, 1 / q, q**-2, 1 / (y * q), p / q**2, q]
    if len(jet) > 4:
        r = jet[3]
        found += [1 / r, 1 / (y * r)]
    if len(jet) > 5:
        found += [1 / jet[-2], 1 / (y * jet[-2])]
    return found


def _factors_of(e: Expr, jet: Sequence[Symbol]) -> list[Expr]:
    """More factors, from the form of e: 1/h(y^(n-1)) for an arbitrary
    function h, 1/A**2 for a sum A(x, y) as the coefficient of y^(n).

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> f, h = Function("f"), Function("h")
    >>> _factors_of(r - p * h(q), (y, p, q, r)), _factors_of((y + f(x)) * r - p, (y, p, q, r))
    ([1/h(q)], [(y + f(x))**(-2)])
    """
    found = [1 / f for f in e.atoms(AppliedUndef) if f.args == (jet[-2],)]
    slope = factor_terms(expand(e).coeff(jet[-1]))
    if slope.is_Add and slope.has(jet[0]) and not slope.has(*jet[1:]):
        found.append(slope**-2)
    return sorted(found, key=str)


def first_integrals(
    e: Expr, x: Symbol, jet: Sequence[Symbol], quadrature: Quadrature
) -> Iterator[tuple[Expr, Expr]]:
    """(mu, F) with mu e = D F for e(x, y, ..., y^(n)), mu = h(x) m(y, y', ...),
    several for one m with several h; x and jet are positive symbols.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r = symbols("x y p q r", positive=True)
    >>> f, integral = Function("f"), lambda e, v: e.integrate(v)
    >>> next(first_integrals(y * r - p * q - f(x) * y**2, x, (y, p, q, r), integral))
    (y**(-2), q/y - Integral(f(x), x))
    >>> next(first_integrals(y * r - p * q - y * q + p**2, x, (y, p, q, r), integral))
    (exp(-x), -p**2*exp(-x) + q*y*exp(-x))
    """
    n = len(jet) - 1
    top = [*jet, *(Dummy(f"y{k}", positive=True) for k in range(n + 1, 2 * n + 1))]
    for m in [*_monomials(jet), *_factors_of(e, jet)]:
        L = expand(m * e)
        if not _may_be_exact(L, x, jet):
            continue
        terms = _euler_terms(L, x, top, n)
        found = _solutions_for_h(terms, x, top)
        if found == 0:
            continue
        for h in [S.One] if found < 0 else _factors_of_x(terms, x, top, quadrature):
            mu = h * m
            F = _integral_of(expand(mu * e), x, jet, quadrature)
            if F is None or not F.has(jet[n - 1]):
                continue
            if _vanishes(_values([mu * e, -_total(F, x, jet).doit()])):
                yield mu, F


def cleared(e: Expr, top: Symbol) -> Expr:
    """e without the denominator of the coefficient of top where that is a sum.

    >>> from sympy import symbols
    >>> x, y, p, C = symbols("x y p C")
    >>> cleared(p / (x + y) + x / (x + y) - C, p), cleared(p / y - C, p)
    (-C*x - C*y + p + x, -C + p/y)
    """
    below = fraction(cancel(expand(e).coeff(top)))[1]
    return expand(cancel(e * below)) if below.is_Add else e


def eliminated(first: Expr, second: Expr, jet: Sequence[Symbol]) -> Expr | None:
    """second without its highest derivative y^(n-1) = jet[-1], from first = 0
    where that is linear in it; None if it is not, or if the two depend on
    each other (y, y', ... do not remain).

    >>> from sympy import symbols
    >>> x, y, p, C = symbols("x y p C", positive=True)
    >>> eliminated(x * p - y - C, p, (y, p)), eliminated(p * y - C, p**2 * y**2, (y, p))
    (C/x + y/x, None)
    """
    *lower, top = jet
    first = expand(first)
    slope = expand(first.diff(top))
    if slope == 0 or slope.has(top):
        return None
    left = expand(second.subs(top, -first.subs(top, 0) / slope))
    return None if _constant_quotient(left, S.One, lower) else left


def named_integrals(equation: Eq, y: Expr, x: Symbol) -> tuple[Eq, dict[Any, Lambda]]:
    """The equation with arbitrary functions G1(x), ... for its unevaluated
    integrals over functions of x, and what these are: the solvers evaluate
    nested integrals numerically, which takes long.

    >>> from sympy import Function, symbols
    >>> x, r = symbols("x r")
    >>> y, f = Function("y")(x), Function("f")
    >>> named, back = named_integrals(Eq(y.diff(x), exp(Integral(f(r), (r, x)))), y, x)
    >>> named.rhs, [g(2 * x) for g in back.values()]
    (exp(G1(x)), [Integral(f(r), (r, 2*x))])
    """
    taken = {f.func.__name__ for f in equation.atoms(Function)}
    taken |= {str(s) for s in equation.free_symbols}
    names = (f"G{k}" for k in count(1) if f"G{k}" not in taken)
    back: dict[Any, Lambda] = {}
    for integral in sorted(equation.atoms(Integral), key=lambda i: (-i.count_ops(), str(i))):
        # the outer ones first; an inner one is gone or occurs elsewhere
        if x in integral.free_symbols and not integral.has(y) and equation.has(integral):
            G: Any = Function(next(names))
            equation = equation.xreplace({integral: G(x)})  # pylint: disable=not-callable
            back[G] = Lambda(x, integral)
    return equation, back
