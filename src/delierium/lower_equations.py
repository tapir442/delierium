"""The equation of lower order that remains of a nonlinear ODE of order >= 3,
not solved: by one order less (order_reductions) or by first integrals
(first_integrals) (#276)."""

from collections.abc import Iterator

from sympy import (
    Dummy,
    Eq,
    Expr,
    Function,
    Symbol,
    ode_order,
)

from delierium.first_integrals import cleared, eliminated, first_integrals
from delierium.ode_basics import _equation, _fresh, _jets, _linear_form
from delierium.operator_reductions import operator_reductions
from delierium.order_reductions import Reduction, reductions
from delierium.partial_solutions import PartialSolution
from delierium.quadratures import _quadrature


def _in_symbols(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[Expr, Symbol, list[Symbol], dict[Expr, Expr]]:
    """The ODE in positive symbols, those of x and of y, y', ..., and the way
    back.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> e, at, jet, back = _in_symbols(y.diff(x) - x * y, y, x)
    >>> e == jet[1] - at * jet[0], e.subs(back)
    (True, -x*y(x) + Derivative(y(x), x))
    """
    w, jets = _jets(_equation(ode), dependent, independent)
    names = {v: Dummy(v.name, positive=True) for v in (independent, *w)}
    values = (dependent, *(dependent.diff(independent, k) for k in range(1, len(w))))
    back = {names[independent]: independent}
    back |= {names[v]: value for v, value in zip(w, values, strict=True)}
    e = jets.subs(names, simultaneous=True).doit()
    return e, names[independent], [names[v] for v in w], back


def _reductions(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[Iterator[Reduction], dict[Expr, Expr]]:
    """The reductions of an ODE of order >= 3 by one order (order_reductions)
    and the way back from their positive symbols.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> found, back = _reductions(y.diff(x, 3) - y.diff(x) ** 3, y, x)
    >>> [r.unknown.subs(back) for r in found][0]
    Derivative(y(x), x)
    """
    e, x, jet, back = _in_symbols(ode, dependent, independent)
    return reductions(e, x, jet), back


def _by_operators(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[tuple[Eq, Expr, Expr]]:
    """The equations that remain for u(x) = G(D) y (operator_reductions) of an
    ODE of order >= 3 that is not linear, the lowest order first; with u(x) and
    G(D) y.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> ((equation, u, G),) = _by_operators(y.diff(x, 4) - y - f(x, y.diff(x, 2) + y), y, x)
    >>> print(equation, G, sep="\\n")
    Eq(-f(x, u(x)) - u(x) + Derivative(u(x), (x, 2)), 0)
    y(x) + Derivative(y(x), (x, 2))
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    e, x, jet, back = _in_symbols(ode, dependent, independent)
    new = Function(_fresh(equation, ["u"])[0])(independent)  # pylint: disable=not-callable
    return [
        (
            Eq(lower.subs(x, independent).subs(u.subs(x, independent), new).doit(), 0),
            new,
            G.subs(back),
        )
        for lower, u, G in operator_reductions(e, x, jet)
    ]


def _lowered(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[PartialSolution]:
    """The equation of one order less that remains of an ODE of order >= 3
    that is not linear (order_reductions), or of a lower one (_by_operators);
    [] if none is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> (found,) = _lowered(y.diff(x, 3) - f(x * y.diff(x) - y), y, x)
    >>> print(found.equation, found.substitution, sep="\\n")
    Eq(-f(u(x)) + Derivative(u(x), (x, 2))/x - Derivative(u(x), x)/x**2, 0)
    Eq(u(x), x*Derivative(y(x), x) - y(x))
    >>> (found,) = _lowered(y.diff(x, 3) - f(y), y, x)
    >>> print(found.variable, found.substitution)
    Eq(s, y(x)) Eq(u(s), Derivative(y(x), x))
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    by_operators = _by_operators(ode, dependent, independent)
    operators = [PartialSolution((), lower, Eq(u, G), None) for lower, u, G in by_operators]
    two_less = any(ode_order(G, dependent) > 1 for _, _, G in by_operators[:1])
    if two_less:
        return operators[:1]
    found, back = _reductions(ode, dependent, independent)
    reduction = next(found, None)
    if reduction is None:
        return operators[:1]
    names = _fresh(equation, ["s", "u"])
    same = reduction.kind == "linear"
    s = independent if same else Symbol(names[0])
    v = reduction.new.args[0]
    new = Function(names[1])(s)  # pylint: disable=not-callable
    lower = reduction.equation.subs(reduction.new, new.func(v)).doit().subs(v, s)
    return [
        PartialSolution(
            (),
            Eq(lower, 0),
            Eq(new, reduction.unknown.subs(back)),
            None if same else Eq(s, reduction.variable.subs(back)),
        )
    ]


def _integral_chain(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Eq]:
    """F1(x, y, ..., y^(n-1)) = C1 for an ODE of order n >= 3 that is not
    linear, by an integrating factor (first_integrals), F2(x, y, ..., C1) =
    C2 for this equation or from a second first integral without y^(n-1),
    and so on down to order 1 or as far as there is one.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> first, second, third = (y.diff(x, k) for k in (1, 2, 3))
    >>> _integral_chain(y * third - first * second - f(x) * y**2, y, x)
    [Eq(Integral(-f(_rho), (_rho, x)) + Derivative(y(x), (x, 2))/y(x), C1)]
    >>> len(_integral_chain(y * y.diff(x, 4) - second**2 - f(x), y, x))
    2
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    w, jets = _jets(equation, dependent, independent)
    names = {v: Dummy(v.name, positive=True) for v in (independent, *w)}
    # exp(a x) is positive for a real parameter a
    names |= {v: Dummy(v.name, real=True) for v in jets.free_symbols - set(names)}
    constants = [Symbol(c) for c in _fresh(equation, [f"C{k}" for k in range(1, n)])]
    values = (dependent, *(dependent.diff(independent, k) for k in range(1, len(w))))
    back = {new: old for old, new in names.items()}
    back |= {names[v]: value for v, value in zip(w, values, strict=True)}
    e = jets.subs(names, simultaneous=True).doit()
    x, jet = names[independent], [names[v] for v in w]
    chain: list[Eq] = []
    while len(jet) > 2:
        integrals = [F for _, F in first_integrals(e, x, jet, lambda f, t: _quadrature(f, t, t))]
        if not integrals:
            break
        integrals.sort(key=lambda F: F.count_ops())
        jet = jet[:-1]
        e = cleared(integrals[0] - constants[len(chain)], jet[-1])
        chain.append(Eq(integrals[0].subs(back), constants[len(chain)]))
        if not any(e.diff(v).has(*jet) for v in jet):
            # linear: solved better as a whole (PZ 5.2.6.67)
            break
        if len(jet) > 2:
            lower = (eliminated(e, F, jet) for F in integrals[1:])
            F = next((F for F in lower if F is not None), None)
            if F is not None:
                jet = jet[:-1]
                e = F - constants[len(chain)]
                chain.append(Eq(F.subs(back), constants[len(chain)]))
    return chain
