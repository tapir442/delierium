"""ODEs of order n in which y occurs only through u = G(D) y, G a polynomial
in D = d/dx with constant coefficients: order n - deg G for u
(Polyanin-Zaitsev 4.2.6.95, 5.2.6.50, 55, 92, 94, #276).

y^(2n) - a**2 y = f(x, y^(n) + a y): D**(2n) - a**2 = (D**n - a) (D**n + a), so
u = y^(n) + a y gives u^(n) - a u = f(x, u). G is the characteristic
polynomial of an argument that is linear in y, y', ..., or a common divisor of
two: y^(5) - y and y'' - y have u = y' - y. Afterwards G(D) y = u(x) is linear.
"""

from collections.abc import Iterator, Sequence
from itertools import combinations, pairwise

from sympy import Add, Dummy, Expr, Function, Poly, S, Symbol, cancel, expand, gcd

from delierium.kernel_factors import _vanishes
from delierium.order_reductions import _inside
from delierium.reduced_curves import _concrete


def _characteristic(e: Expr, x: Symbol, jet: Sequence[Symbol], D: Symbol) -> Poly | None:
    """G(D), monic, for e = c G(D) y + g(x), None if e is not of this form.

    >>> from sympy import symbols
    >>> x, y, p, q, a, D = symbols("x y p q a D")
    >>> _characteristic(2 * q + a * y + x, x, (y, p, q), D)
    Poly(D**2 + a/2, D, domain='QQ[a]')
    >>> _characteristic(q + x * y, x, (y, p, q), D)
    """
    slopes = [e.diff(v) for v in jet]
    if all(c == 0 for c in slopes) or any(c.has(x, *jet) for c in slopes):
        return None
    top = next(c for c in reversed(slopes) if c != 0)
    return Poly(Add(*(cancel(c / top) * D**k for k, c in enumerate(slopes))), D)


def _operators(e: Expr, x: Symbol, jet: Sequence[Symbol], D: Symbol) -> list[Poly]:
    """G(D) of two or more terms to try, the highest degree first.

    >>> from sympy import symbols
    >>> x, y, p, q, r, n, D = symbols("x y p q r n D")
    >>> [G.as_expr() for G in _operators((r - y) ** n + (q - y) ** n, x, (y, p, q, r), D)]
    [D**2 - 1, D - 1]
    """
    given = [_characteristic(a, x, jet, D) for a in _inside(e)]
    found = list(dict.fromkeys(G for G in given if G is not None))
    found += [Poly(gcd(G, H), D).monic() for G, H in combinations(found, 2)]
    order = len(jet) - 1
    # equal ones may have different domains, QQ[a] and QQ(a)
    usable = {G.as_expr(): G for G in found if 0 < G.degree() < order and len(G.terms()) > 1}
    return sorted(usable.values(), key=lambda G: (-G.degree(), str(G)))


def operator_reductions(
    e: Expr, x: Symbol, jet: Sequence[Symbol]
) -> Iterator[tuple[Expr, Expr, Expr]]:
    """(E, u(x), G(D) y) with E(x, u, u', ...) = 0 for e(x, y, y', ...) = 0,
    G(D) y in the symbols jet.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, r, s, a = symbols("x y p q r s a", positive=True)
    >>> e = s - a**2 * y - Function("f")(x, q + a * y)
    >>> next(operator_reductions(e, x, (y, p, q, r, s)))
    (-a*u(x) - f(x, u(x)) + Derivative(u(x), (x, 2)), u(x), a*y + q)
    """
    u = Function("u")(x)  # pylint: disable=not-callable
    for G in _operators(e, x, jet, Dummy("D")):
        m = G.degree()
        c = [G.coeff_monomial((k,)) for k in range(m)]
        marks = [Dummy(f"u{k}") for k in range(len(jet) - m)]
        follows = dict(pairwise(jet[:m]))
        # y^(m), y^(m+1), ... in y, ..., y^(m-1), u, u', ...
        value = marks[0] - Add(*(a * v for a, v in zip(c, jet, strict=False)))
        follows |= {jet[m - 1]: value} | dict(pairwise(marks))
        values = {jet[m]: value}
        for v in jet[m + 1 :]:
            value = expand(Add(*(value.diff(w) * slope for w, slope in follows.items())))
            values[v] = value
        reduced = expand(e.subs(values, simultaneous=True))
        left = [v for v in jet[:m] if reduced.has(v)]
        if left:
            if not all(_vanishes(_concrete([reduced.diff(v)])) for v in left):
                continue
            reduced = reduced.subs(dict.fromkeys(left, S.One))
        if not reduced.has(*marks[1:]):
            continue
        reduced = reduced.subs({w: u.diff(x, k) for k, w in enumerate(marks)}).doit()
        yield reduced, u, Add(jet[m], *(a * v for a, v in zip(c, jet, strict=False)))
