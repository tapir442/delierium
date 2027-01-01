"""Equations y'' = y'**l (A x**n1 y**m1 + B x**n2 y**m2) (handbook 2.4, 2.6.2, 2.7; #276).

Transformations link them like the Emden-Fowler equations (emden_fowler), one of them is
new: for y'' = y'**l (A x**a y + B x**b) the function u = y'**(1 - l) of t = x**(a + 1)
satisfies an equation u'' = ... without u'. An equation at the end of a chain is solved
if it is autonomous, so in s for x = exp(s), y = exp(s/2) w, or Airy's equation with a
constant; its curves are mapped back together with their slope, without integration."""

from collections.abc import Callable, Iterator, Sequence
from typing import NamedTuple

from sympy import (
    Add,
    Dummy,
    Expr,
    Integral,
    Rational,
    S,
    Symbol,
    airyai,
    airybi,
    cancel,
    exp,
    expand,
    log,
    pi,
    powsimp,
    sqrt,
)

from delierium.emden_fowler import emden_fowler_parameters
from delierium.ode_classes import Curve

__all__ = ["two_term_curves", "two_term_path", "two_terms"]


class Term(NamedTuple):
    """c x**n y**m y'**l."""

    c: Expr
    n: Expr
    m: Expr
    l: Expr


type Terms = tuple[Term, Term]


class SlopeCurve(NamedTuple):
    """A curve x, y with its slope p = dy/dx."""

    x: Expr
    y: Expr
    p: Expr


# curves with positive symbols for parts of them, and the values of these
type Ends = Iterator[tuple[SlopeCurve, dict[Expr, Expr]]]


def two_terms(rhs: Expr, x: Symbol, w0: Symbol, w1: Symbol) -> Terms | None:
    """The two terms of y'' = rhs, in the jet symbols w0 = y, w1 = y'; None if
    rhs is no such sum.

    >>> from sympy import symbols
    >>> x, w0, w1, A = symbols("x w0 w1 A")
    >>> [tuple(t) for t in two_terms(w1**2 * (A * w0 + x), x, w0, w1)]
    [(1, 1, 0, 2), (A, 0, 1, 2)]
    >>> two_terms(w0 + x + 1, x, w0, w1) is None
    True
    """
    found = [emden_fowler_parameters(t, x, w0, w1) for t in Add.make_args(expand(rhs))]
    if len(found) != 2 or found[0] is None or found[1] is None:
        return None
    first, second = sorted((Term(*found[0]), Term(*found[1])), key=lambda t: str(t[1:]))
    return second, first


def _swap(terms: Terms) -> Terms:
    """x <-> y."""
    first, second = (Term(-c, m, n, cancel(3 - l)) for c, n, m, l in terms)
    return first, second


def _projective(terms: Terms) -> Terms | None:
    """x = 1/t, y = w/t, without y' only."""
    if any(t.l != 0 for t in terms):
        return None
    first, second = (Term(c, cancel(-n - m - 3), m, l) for c, n, m, l in terms)
    return first, second


def _linear_first(terms: Terms) -> Terms | None:
    """The terms of y'' = y'**l (A x**a y + B x**b), l != 1, a != -1, a != b, in this
    order; None for another equation."""
    for first, second in (terms, terms[::-1]):
        if (
            first.l == second.l != 1
            and (first.m, second.m) == (1, 0)
            and first.n not in (-1, second.n)
        ):
            return first, second
    return None


def _by_slope(terms: Terms) -> Terms | None:
    """u = y'**(1 - l) in t = x**(a + 1) for _linear_first: then
    u'' = (1 - l)/(a + 1)**2 x**(-a) (A u**(1/(1 - l)) + B (b - a) x**(b - a - 1)).

    >>> from sympy import symbols
    >>> A, B = symbols("A B")
    >>> terms = Term(A, S.Zero, S.One, S(2)), Term(B, S.One, S.Zero, S(2))
    >>> [tuple(t) for t in _by_slope(terms)]
    [(-A, 0, -1, 0), (-B, 0, 0, 0)]
    """
    if (ordered := _linear_first(terms)) is None:
        return None
    (A, a, _, l), (B, b, _, _) = ordered
    c = (1 - l) / (a + 1) ** 2
    return (
        Term(cancel(c * A), cancel(-a / (a + 1)), cancel(1 / (1 - l)), S.Zero),
        Term(cancel(c * B * (b - a)), cancel((b - 2 * a - 1) / (a + 1)), S.Zero, S.Zero),
    )


def _to_slope(terms: Terms) -> Terms | None:
    """The inverse of _by_slope, for y'' = A x**n y**m + B x**k.

    >>> from sympy import symbols
    >>> A, B = symbols("A B")
    >>> terms = Term(-A, S.Zero, S(-1), S.Zero), Term(-B, S.Zero, S.Zero, S.Zero)
    >>> [tuple(t) for t in _to_slope(terms)]
    [(A, 0, 1, 2), (B, 1, 0, 2)]
    """
    if any(t.l != 0 for t in terms):
        return None
    for (A, n, m, _), (B, k, free, _) in (terms, terms[::-1]):
        if free == 0 and m != 0 and -1 not in (n, k):
            a = cancel(-n / (n + 1))
            b = cancel(k * (a + 1) + 2 * a + 1)
            c, l = m * (a + 1) ** 2, cancel(1 - 1 / m)
            return Term(cancel(c * A), a, S.One, l), Term(cancel(c * B / (b - a)), b, S.Zero, l)
    return None


_MAPS: dict[str, Callable[[Terms], Terms | None]] = {
    "swap": _swap,
    "projective": _projective,
    "by slope": _by_slope,
    "to slope": _to_slope,
}


def _back(curve: SlopeCurve, name: str, before: Terms) -> SlopeCurve:
    """The curve before the step name, where the equation has the terms before.

    >>> from sympy import symbols
    >>> t = symbols("t", positive=True)
    >>> tuple(_back(SlopeCurve(t, t**2, 2 * t), "swap", ()))
    (t**2, t, 1/(2*t))
    """
    x, y, p = curve
    if name == "swap":
        return SlopeCurve(y, x, 1 / p)
    if name == "projective":
        return SlopeCurve(1 / x, y / x, y - x * p)
    if name == "by slope":
        ordered = _linear_first(before)
        assert ordered is not None
        (A, a, _, l), (B, b, _, _) = ordered
        x = powsimp(x ** (1 / (a + 1)))
        first = ((a + 1) / (1 - l) * p - B * powsimp(x ** (b - a))) / A
        return SlopeCurve(x, first, powsimp(y ** (1 / (1 - l))))
    after = _to_slope(before)
    assert after is not None
    (A, a, _, l), (B, b, _, _) = after
    slope = (1 - l) / (a + 1) * (A * y + B * powsimp(x ** (b - a)))
    return SlopeCurve(powsimp(x ** (a + 1)), powsimp(p ** (1 - l)), slope)


def _exponents(terms: Terms) -> frozenset[tuple[Expr, ...]]:
    return frozenset(t[1:] for t in terms)


_AIRY = frozenset({(S.Zero, S.Zero, S.Zero), (S.One, S.One, S.Zero)})


def _autonomous(terms: Terms) -> bool:
    return all(t.n == t.l == 0 for t in terms)


def _homogeneous(terms: Terms) -> bool:
    """Whether y'' = ... is autonomous in s for x = exp(s), y = exp(s/2) w."""
    return all(t.l == 0 and cancel(2 * t.n + t.m + 3) == 0 for t in terms)


def _is_end(terms: Terms) -> bool:
    return _autonomous(terms) or _homogeneous(terms) or _exponents(terms) == _AIRY


def two_term_path(terms: Terms, depth: int = 9) -> tuple[list[tuple[str, Terms]], Terms] | None:
    """The shortest chain of transformations to one with _is_end: the steps
    with the terms before each, and the terms at the end. None if no chain of at most
    depth steps reaches one.

    >>> from sympy import symbols
    >>> A, B = symbols("A B")
    >>> terms = Term(A, S.Zero, S.One, S(2)), Term(B, S.One, S.Zero, S(2))
    >>> [name for name, _ in two_term_path(terms)[0]]
    ['by slope']
    """
    frontier: list[tuple[Terms, list[tuple[str, Terms]]]] = [(terms, [])]
    seen = {_exponents(terms)}
    for _ in range(depth + 1):
        following = []
        for current, path in frontier:
            if _is_end(current):
                return path, current
            for name, step in _MAPS.items():
                image = step(current)
                if image is not None and _exponents(image) not in seen:
                    seen.add(_exponents(image))
                    following.append((image, [*path, (name, current)]))
        frontier = following
    return None


def _autonomous_ends(
    terms: Sequence[Term], t: Symbol, constants: tuple[Symbol, Symbol]
) -> Iterator[tuple[Expr, Expr, dict[Expr, Expr]]]:
    """x and y' of the solutions of y'' = sum c y**m, in t = y."""
    C1, C2 = constants
    rho, s, J = Dummy("rho", positive=True), Dummy("s", positive=True), Dummy("J", positive=True)
    square = C1 + sum(
        2 * c * (log(t) if m == -1 else t ** (m + 1) / (m + 1)) for c, _, m, _ in terms
    )
    values: dict[Expr, Expr] = {s: square, J: Integral(1 / sqrt(square.subs(t, rho)), (rho, t))}
    for sign in (1, -1):
        yield C2 + sign * J, sign * sqrt(s), values


def _ends(terms: Terms, t: Symbol, constants: tuple[Symbol, Symbol]) -> Ends:
    """The solutions of an equation with _is_end."""
    if _autonomous(terms):
        for x, p, values in _autonomous_ends(terms, t, constants):
            yield SlopeCurve(x, t, p), values
    elif _homogeneous(terms):
        quarter = Term(Rational(1, 4), S.Zero, S.One, S.Zero)
        for s, p, values in _autonomous_ends([*terms, quarter], t, constants):
            yield SlopeCurve(exp(s), exp(s / 2) * t, exp(-s / 2) * (p + t / 2)), values
    else:
        (A, *_), (B, *_) = sorted(terms, key=lambda term: term.n == 0)
        C1, C2 = constants
        k = A ** Rational(1, 3)
        rho, y, p = (
            Dummy("rho", positive=True),
            Dummy("y", positive=True),
            Dummy("p", positive=True),
        )
        first, second = airyai(k * t), airybi(k * t)
        # variation of the constants, the Wronskian is k/pi
        u = C1 - pi * B / k * Integral(second.subs(t, rho), (rho, t))
        v = C2 + pi * B / k * Integral(first.subs(t, rho), (rho, t))
        values = {y: u * first + v * second, p: u * first.diff(t) + v * second.diff(t)}
        yield SlopeCurve(t, y, p), values


def _named_sums(curve: SlopeCurve, values: dict[Expr, Expr]) -> SlopeCurve:
    """The curve with a positive symbol for each sum in it, added to values: the
    roots of a power of a sum would give Abs."""

    def name(e: Expr) -> Expr:
        if not e.is_Add:
            return e
        values[symbol := Dummy("sum", positive=True)] = e
        return symbol

    return SlopeCurve(*(name(e) for e in curve))


def two_term_curves(
    path: Sequence[tuple[str, Terms]], image: Terms, constants: tuple[Symbol, Symbol]
) -> list[Curve]:
    """Curves (t, x, y) of the solutions of the equation at the start of the path
    (two_term_path), whose end is image. The powers hold on one branch: to be checked.

    >>> from sympy import symbols
    >>> A, B, C1, C2 = symbols("A B C1 C2")
    >>> terms = Term(A, S.Zero, S.One, S(2)), Term(B, S.One, S.Zero, S(2))
    >>> len(two_term_curves(*two_term_path(terms), (C1, C2)))
    2
    """
    t, plain = Symbol("p", positive=True), Symbol("p")
    result = []
    for curve, values in _ends(image, t, constants):
        curve = _named_sums(curve, values)
        for name, before in reversed(path):
            curve = _named_sums(_back(curve, name, before), values)
        x, y = curve.x, curve.y
        while x.has(*values) or y.has(*values):
            x, y = x.xreplace(values), y.xreplace(values)
        result.append((plain, x.xreplace({t: plain}), y.xreplace({t: plain})))
    return result
