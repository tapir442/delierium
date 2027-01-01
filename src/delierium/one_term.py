"""Equations y'' = f(x, y) that a change of x and y = phi(x) w turns into an Emden-Fowler
equation w'' = A X**n w**m with one term (handbook 2.7.1, 2.7.2; #276).

Two kinds: y'' = x**(-2) (k y + A y**m) by y = x**q w with q (q - 1) = k, and y'' =
A (a x + b)**n (c x + d)**(-n - m - 3) y**m by X = (a x + b)/(c x + d), y = (c x + d) w.
Both also for x as a function of y, that is y'' = -f(y, x) y'**3."""

from collections.abc import Callable, Iterator
from typing import NamedTuple

from sympy import (
    Add,
    Expr,
    Mul,
    Poly,
    Rational,
    S,
    Symbol,
    cancel,
    expand,
    factor,
    powdenest,
    powsimp,
    sqrt,
)

from delierium.emden_fowler import (
    EmdenFowler,
    emden_fowler_curves,
    emden_fowler_parameters,
    emden_fowler_path,
)
from delierium.ode_classes import Curve

__all__ = ["OneTerm", "one_term", "one_term_curves"]


class OneTerm(NamedTuple):
    """The parameters (A, n, m, 0) of the Emden-Fowler equation, and x, y of a point (X, w)."""

    image: EmdenFowler
    back: Callable[[Expr, Expr], tuple[Expr, Expr]]


def _is_odd(n: Expr) -> bool:
    return bool(n.is_integer and n.is_odd)


def _has_two_symmetries(image: EmdenFowler) -> bool:
    """Whether w'' = A X**n w**m has two symmetries: it is autonomous, also in 1/X, or
    w**2 with n = -15/7 or -20/7 (w**2 with a linear term).

    >>> from sympy import Rational, symbols
    >>> A = symbols("A")
    >>> [_has_two_symmetries((A, n, S(2), S.Zero)) for n in (S.Zero, S(-5), S(1))]
    [True, True, False]
    """
    _, n, m, _ = image
    square = m == 2 and n in (Rational(-15, 7), Rational(-20, 7))
    return n == 0 or cancel(n + m + 3) == 0 or square


def _root(k: Expr) -> Expr:
    """A root q of q (q - 1) = k, rational in the parameters if 1 + 4 k is a square.

    >>> from sympy import Rational, symbols
    >>> m = symbols("m")
    >>> _root(Rational(15, 4)), _root(-2 * (m + 1) / (m + 3) ** 2)
    (-3/2, 2/(m + 3))
    """
    root = Mul(
        *(
            base ** (e / 2) if e.is_even else sqrt(base**e)
            for base, e in factor(1 + 4 * k).as_powers_dict().items()
        )
    )
    return factor((1 - root) / 2)


def _by_power(rhs: Expr, x: Symbol, y: Symbol) -> OneTerm | None:
    """y'' = x**(-2) (k y + A y**m), k != 0, -1/4, by y = x**q w, X = x**(1 - 2 q).

    >>> from sympy import symbols
    >>> x, y, A = symbols("x y A")
    >>> _by_power((2 * y + A / y**2) / x**2, x, y).image
    (A/9, -1, -2, 0)
    """
    terms = Add.make_args(expand(rhs * x**2))
    linear = [t for t in terms if not cancel(t / y).has(x, y)]
    other = factor(Add(*(t for t in terms if t not in linear)))
    if not linear or other == 0:
        return None
    k = factor(Add(*linear) / y)
    parameters = emden_fowler_parameters(other, x, y, Symbol("_"))
    if parameters is None or parameters[1] != 0 or cancel(1 + 4 * k) == 0:
        return None
    A, _, m, _ = parameters
    q = _root(k)
    power = factor(1 - 2 * q)
    image = A / power**2, cancel((q * (m + 3) - 2) / power), m, S.Zero

    def back(X: Expr, w: Expr) -> tuple[Expr, Expr]:
        old = powsimp(X ** cancel(1 / power))
        return old, powsimp(X ** cancel(q / power)) * w

    return OneTerm(image, back)


def _without_powers(product: Expr, x: Symbol) -> list[tuple[Expr, Expr]]:
    """The bases and exponents of a product, the lowest power of x taken out of the sums.

    >>> from sympy import Rational, symbols
    >>> x, a, b = symbols("x a b")
    >>> _without_powers((a * x ** Rational(5, 2) + b * x ** Rational(3, 2)) ** 4, x)
    [(a*x + b, 4), (x, 6)]
    """
    result = []
    for base, e in product.as_powers_dict().items():
        lowest = S.Zero
        if base.is_Add:
            exponents = [t.as_coeff_exponent(x)[1] for t in base.args]
            if all(n.is_Rational for n in exponents):
                lowest = min(exponents)
        result.append((Add(*(expand(t / x**lowest) for t in Add.make_args(base))), e))
        if lowest != 0:
            result.append((x, lowest * e))
    return result


def _linear_powers(f: Expr, x: Symbol) -> tuple[Expr, dict[tuple[Expr, Expr], Expr]] | None:
    """c and the exponents e of f = c prod (a x + b)**e, by (a, b); None for another f.

    >>> from sympy import sqrt, symbols
    >>> x, a, b = symbols("x a b")
    >>> _linear_powers(3 / sqrt(a * x**5 + b * x**4), x)
    (3, {(1, 0): -2, (a, b): -1/2})
    """
    c, rest = powdenest(factor(f), force=True).as_independent(x, as_Add=False)
    powers: dict[tuple[Expr, Expr], Expr] = {}
    for base, e in _without_powers(rest, x):
        if e.has(x) or not base.is_polynomial(x):
            return None
        content, factors = Poly(base, x).factor_list()
        c *= content**e
        for p, multiplicity in factors:
            if p.degree() == 0:
                c *= p.as_expr() ** (e * multiplicity)
                continue
            if p.degree() != 1:
                return None
            key = p.nth(1), p.nth(0)
            powers[key] = powers.get(key, S.Zero) + e * multiplicity
    return c, {key: e for key, e in powers.items() if cancel(e) != 0}


def _by_projection(rhs: Expr, x: Symbol, y: Symbol) -> OneTerm | None:
    """y'' = A (a x + b)**n (c x + d)**(-n - m - 3) y**m by X = (a x + b)/(c x + d).

    >>> from sympy import symbols
    >>> x, y, A, B = symbols("x y A B")
    >>> _by_projection((A * x**4 + B * x**3) / y**7, x, y).image
    (B**(-2), 3, -7, 0)
    """
    coefficient, power = factor(rhs).as_independent(y, as_Add=False)
    m = power.as_powers_dict().get(y, S.Zero)
    if coefficient == 0 or m.has(x, y) or cancel(power / y**m) != 1:
        return None
    found = _linear_powers(coefficient, x)
    if found is None or len(found[1]) != 2:
        return None
    A, powers = found
    ((a, b), n), ((c, d), other) = powers.items()
    if cancel(n + other + m + 3) != 0:
        return None
    if not _is_odd(n) and _is_odd(other):
        (a, b), n, (c, d) = (c, d), other, (a, b)
    determinant = a * d - b * c

    def back(X: Expr, w: Expr) -> tuple[Expr, Expr]:
        scale = a - c * X
        return (d * X - b) / scale, determinant * w / scale

    return OneTerm((A / determinant**2, n, m, S.Zero), back)


def one_term(rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol) -> OneTerm | None:
    """The Emden-Fowler equation for y'' = rhs in the jet symbols w0 = y, w1 = y',
    None if rhs is of neither kind, or of the first with two symmetries: these solve it
    with a shorter result, but not y'' = f(y, x) y'**3 with a symbolic power of x.

    >>> from sympy import symbols
    >>> x, w0, w1, A = symbols("x w0 w1 A")
    >>> form = one_term(-(w1**3) * (20 * x + A / x**2) / w0**2, x, w0, w1)
    >>> form.image
    (A/81, -2/3, -2, 0)
    >>> one_term(w0 + x, x, w0, w1) is None
    True
    """
    if not rhs.has(w1):
        power_form = _by_power(rhs, x, w0)
        if power_form and _has_two_symmetries(power_form.image):
            return None
        return power_form or _by_projection(rhs, x, w0)
    coefficient, power = factor(rhs).as_independent(w1, as_Add=False)
    if power != w1**3:
        return None
    exchanged = Mul(-1, coefficient)
    form = _by_power(exchanged, w0, x)
    if form and form.image[2].is_number and _has_two_symmetries(form.image):
        return None
    form = form or _by_projection(exchanged, w0, x)
    if form is None:
        return None
    direct = form.back
    return OneTerm(form.image, lambda X, w: direct(X, w)[::-1])


def one_term_curves(form: OneTerm, constants: tuple[Symbol, Symbol]) -> Iterator[list[Curve]]:
    """Curves (t, x, y) by the solutions of the Emden-Fowler equation, [] if these are
    not known; for an odd n then those by -X with -A, real where the others are not. The
    powers hold on one branch: to be checked.

    >>> from sympy import symbols
    >>> x, w0, w1, A, C1, C2 = symbols("x w0 w1 A C1 C2")
    >>> form = one_term((A * x + 1) / (x * w0) ** 2, x, w0, w1)
    >>> [len(curves) for curves in one_term_curves(form, (C1, C2))]
    [2, 2]
    """
    A, n, m, l = form.image
    path = [] if 0 in (n, m) else emden_fowler_path(form.image)
    for sign in (1, -1) if _is_odd(n) else (1,):
        curves = emden_fowler_curves((sign * A, n, m, l), path, constants)
        yield [(t, *form.back(sign * X, w)) for t, X, w in curves]
