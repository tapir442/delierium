"""lambda-symmetries of second-order ODEs (#155).

The vector field d/dy is a lambda-symmetry of y'' = f(x, y, y') for a function
lambda(x, y, y') if

    D lambda + lambda**2 = f_y + lambda f_y',    D = d/dx + y' d/dy + f d/dy'

(Muriel, Romero: the prolongation with D + lambda in place of D). An ODE without
point symmetries can have one. An invariant w(x, y, y') of its prolongation
(w_y + lambda w_y' = 0) then satisfies an equation of first order, D w = H(x, w),
and its solution is a first integral of the ODE.

How it works: y'' = b2 y'**2 + b1 y' + b0, b_i(x, y), and lambda = b2 y' + b.
The condition for lambda is

    b_y = b1_y - b2_x,    b_x + b**2 - b1 b = b0_y - b2 b0.

With S1 = b1_y - 2 b2_x (Muriel, Romero 2009):

* S1 != 0: the two conditions differentiated give b = S2/S1, so there is at most
  one lambda, found without a search. w = m y' - G, m = exp(-int b2 dy), G =
  int m b dy, satisfies the linear equation w' = h(x) w + k(x). A first
  integral, and an equation of first order for y remains.
* S1 = 0: b exists if and only if the ODE is linear for u = int m dy; then it is
  not unique (a Riccati equation in x), and u is the better result.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from sympy import Add, Expr, Integer, S, Symbol, cancel, exp, expand, lerchphi, nan, oo, zoo

from delierium.kernel_factors import _vanishes
from delierium.reduced_curves import _powers, _short
from delierium.remaining_equations import _antiderivative, _in_slope

type Quadrature = Callable[[Expr, Symbol], Expr]
type Jet = tuple[Symbol, Symbol, Symbol, Symbol]


@dataclass(frozen=True)
class LambdaReduction:
    """lambda = lam for d/dy, its invariant w = m y' - G with w' = h(x) w + k(x)."""

    lam: Expr
    m: Expr
    G: Expr
    h: Expr
    k: Expr

    def invariant(self, slope: Expr) -> Expr:
        """w at y' = slope."""
        return self.m * slope - self.G


def _in_x(e: Expr, y: Symbol) -> Expr | None:
    """e without y, on which it does not depend; None if it does.

    >>> from sympy import symbols
    >>> x, y = symbols("x y", positive=True)
    >>> _in_x((x * y + x) / (y + 1), y), _in_x(x + y, y)
    (x, None)
    >>> _in_x((x * y - x) / (y - 1), y)  # 0/0 at y = 1
    x
    """
    if not e.has(y):
        return e
    if not _vanishes([e.diff(y).doit(), S.Zero]):
        return None
    short = _short(e)
    if not short.has(y):
        return short
    # any y does, but for the poles of single terms
    values = (short.subs(y, Integer(n)).doit() for n in range(1, 6))
    return next((_short(v) for v in values if not v.has(nan, zoo, oo, -oo)), None)


def _slopes(second: Expr, jet: Jet) -> list[Expr] | None:
    """b0, b1, b2 in lowest terms, None if y'' is not quadratic in y'."""
    b = _in_slope(second, jet)
    if b is None or any(c.has(jet[2], jet[3]) for c in b):
        return None
    return [cancel(c) for c in b]


def lambda_reduction(second: Expr, jet: Jet, quadrature: Quadrature) -> LambdaReduction | None:
    """The lambda-symmetry d/dy of y'' = second, quadratic in y', with S1 != 0;
    None if there is none. jet: positive symbols for x, y, y', y''.

    >>> from sympy import symbols
    >>> x, y, p, q, a, b = symbols("x y p q a b", positive=True)
    >>> second = -(2 * a * y + b * x) * p - a * b * x * y**2
    >>> found = lambda_reduction(second, (x, y, p, q), lambda e, v: e.integrate(v))  # 2.8.1.32
    >>> found.lam, found.invariant(p), found.h, found.k
    (-2*a*y, a*y**2 + p, -b*x, 0)
    >>> lambda_reduction(p**2 + x * y**3, (x, y, p, q), lambda e, v: e.integrate(v))
    """
    x, y, p, _ = jet
    b = _slopes(second, jet)
    if b is None:
        return None
    b0, b1, b2 = b
    # every part in lowest terms: together they are too large for cancel, and the
    # integral of m part may take minutes otherwise (PZ 3.2.4.140)
    by_y = cancel((b1.diff(y) - b2.diff(x)).doit())
    s1 = [b1.diff(y).doit(), -2 * b2.diff(x).doit()]
    if _vanishes(s1):
        return None
    # the second condition differentiated by y, the first one put in
    of_b0 = cancel(cancel(b0.diff(y).doit() - b2 * b0).diff(y).doit())
    s2 = cancel(of_b0 - cancel(by_y.diff(x).doit()) + cancel(b1 * by_y))
    part = _short(cancel(s2 / cancel(Add(*s1))))
    if not _vanishes([part.diff(y).doit(), -by_y]) or not _vanishes(
        [part.diff(x).doit(), part**2, -b1 * part, -b0.diff(y).doit(), b2 * b0]
    ):
        return None
    m = _powers(exp(-_antiderivative(b2, y, quadrature)))
    G = Add(*(_antiderivative(t, y, quadrature) for t in Add.make_args(expand(cancel(m * part)))))
    h = _in_x(expand(m.diff(x).doit() / m + b1 - part), y)
    if h is None:
        return None
    k = _in_x(expand(m * b0 - G.diff(x).doit() + h * G), y)
    if k is None or k.has(lerchphi):
        # lerchphi(1, 1, a) is infinite, not found by _in_x
        return None
    return LambdaReduction(b2 * p + part, m, G, h, k)


def first_integral_of(
    found: LambdaReduction, x: Symbol, quadrature: Quadrature
) -> tuple[Expr, Expr]:
    """r(x), s(x) with r w - s constant on the solutions.

    >>> from sympy import symbols
    >>> x, m = symbols("x m", positive=True)
    >>> first_integral_of(LambdaReduction(m, m, m, 1 / x, x), x, lambda e, v: e.integrate(v))
    (1/x, x)
    """
    r = _powers(exp(-_antiderivative(found.h, x, quadrature)))
    s = quadrature(_powers(expand(r * found.k)), x) if found.k != 0 else S.Zero
    return r, s


def linear_in(second: Expr, jet: Jet, quadrature: Quadrature) -> tuple[Expr, list[Expr]] | None:
    """u(x, y) and [c0, c1, c2] with u'' = c2 u' + c1 u + c0, c_i(x), for y'' =
    second quadratic in y' with S1 = 0; None if there is no such u = int m dy.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> linear_in(-(p**2) / y - x * y, (x, y, p, q), lambda e, v: e.integrate(v))
    (y**2/2, [0, -2*x, 0])
    """
    x, y, *_ = jet
    b = _slopes(second, jet)
    if b is None:
        return None
    b0, b1, b2 = b
    if not _vanishes([2 * b2.diff(x).doit(), -b1.diff(y).doit()]):
        return None
    m = _powers(exp(-_antiderivative(b2, y, quadrature)))
    u = _antiderivative(m, y, quadrature)
    by_x = u.diff(x).doit()
    c2 = _in_x(expand(2 * m.diff(x).doit() / m + b1), y)
    if c2 is None:
        return None
    rest = expand(by_x.diff(x).doit() + m * b0 - c2 * by_x)
    c1 = _in_x(expand(rest.diff(y).doit() / m), y)
    c0 = None if c1 is None else _in_x(expand(rest - c1 * u), y)
    return None if c0 is None else (u, [c0, c1, c2])
