"""Systems of differential equations solved for one leader per equation
(#21): the reduction of an expression on the solutions of the system, for
the determining equations of systems of PDEs."""

from collections.abc import Callable, Iterator, Sequence
from itertools import chain, permutations, product
from typing import Any

from sympy import (
    Basic,
    Derivative,
    Dummy,
    Expr,
    Poly,
    Symbol,
    default_sort_key,
    diff,
    numer,
    solve,
    together,
)
from sympy.polys.polyerrors import PolynomialError


def _polynomial_in(eq: Expr, d: Basic) -> Poly | None:
    """The numerator of eq as a polynomial in d (a derivative), None if it
    is none.

    >>> from sympy import Function, sqrt, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _polynomial_in(x * y.diff(x) ** 2 + y, y.diff(x)).all_coeffs()
    [x, 0, y(x)]
    >>> _polynomial_in(sqrt(y.diff(x)) + y, y.diff(x)) is None
    True
    """
    h = Dummy()
    try:
        return Poly(numer(together(eq.xreplace({d: h}))), h)
    except PolynomialError:
        return None


def _multi_index(d: Derivative, indep: list[Symbol]) -> tuple[int, ...]:
    """How often d differentiates by each independent variable.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> _multi_index(Function("u")(x, t).diff(x, 2, t), [x, t])
    (2, 1)
    """
    counts = dict(d.variable_count)
    return tuple(int(counts.get(v, 0)) for v in indep)


def _pde_system_reduction(
    eqs: Sequence[Expr], dep: list[Expr], indep: list[Symbol]
) -> Callable[[Expr], Expr]:
    """Solve a system of PDEs for one leading derivative per equation and
    return the function that replaces every derivative of a leader by its
    value on the solutions of the system.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> u, v = Function("u")(x, t), Function("v")(x, t)
    >>> reduce = _pde_system_reduction(
    ...     [u.diff(t) - v.diff(x), v.diff(t) - u.diff(x)], [u, v], [x, t]
    ... )
    >>> reduce(u.diff(t, 2))
    Derivative(u(x, t), (x, 2))
    """
    forms = _pde_solved_forms(eqs, dep, indep)
    first = next(forms, None)
    if first is None:
        raise NotImplementedError(
            "no leading derivatives of distinct dependent variables for the equations"
        )
    found = next((form for form in chain([first], forms) if _orderly(form, indep)), None)
    if found is None:
        raise NotImplementedError("the reduction of the system by its equations may not terminate")
    rhs = found

    def leader_of(d: Derivative) -> tuple[tuple[int, ...], Expr] | None:
        return _leader_of(rhs, d, indep)

    def reducible(expr: Expr) -> list[Derivative]:
        return [d for d in expr.atoms(Derivative) if leader_of(d) is not None]

    def reduce_on_system(expr: Expr) -> Expr:
        while derivatives := reducible(expr):
            replacements = {}
            for d in derivatives:
                rest, value = leader_of(d)  # type: ignore[misc]
                pairs = [(v, n) for v, n in zip(indep, rest, strict=True) if n]
                replacements[d] = diff(value, *pairs) if pairs else value
            expr = expr.xreplace(replacements)
        return expr

    return reduce_on_system


def _leader_of(
    rhs: dict[Expr, tuple[tuple[int, ...], Expr]], d: Derivative, indep: list[Symbol]
) -> tuple[tuple[int, ...], Expr] | None:
    """(the differentiations left, the value of the leader) if d is a
    derivative of a leader of rhs, else None."""
    if d.expr not in rhs:
        return None
    lead, value = rhs[d.expr]
    counts = _multi_index(d, indep)
    if all(c >= m for c, m in zip(counts, lead, strict=True)):
        return tuple(c - m for c, m in zip(counts, lead, strict=True)), value
    return None


def _orderly(rhs: dict[Expr, tuple[tuple[int, ...], Expr]], indep: list[Symbol]) -> bool:
    """Whether some orderly ranking puts every derivative in the values of
    rhs below the leader it is the value of, so that the reduction
    terminates. A ranking compares the order first, then the dependent
    variables (by a rank) and the orders by each variable (in some order of
    the variables), either one first; differentiation keeps it. All the
    derivatives count, not only those reducible as they stand: a value
    differentiated can contain derivatives of leaders (CRC 2, 15.8, F_x =
    f(P_x, ...), P_xxx = g(F_xxx, ...) never ended, #176).

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> u, v = Function("u")(x, t), Function("v")(x, t)
    >>> _orderly({u: ((0, 1), v.diff(x)), v: ((0, 1), u.diff(x))}, [x, t])
    True
    >>> _orderly({u: ((1, 0), v.diff(t)), v: ((0, 1), u.diff(x, 2))}, [x, t])
    False
    >>> _orderly({u: ((1, 0), v.diff(x)), v: ((3, 0), u.diff(x, 3))}, [x, t])
    False
    """
    pairs = [
        (f, lead, d.expr, _multi_index(d, indep))
        for f, (lead, value) in rhs.items()
        for d in value.atoms(Derivative)
        if d.expr in rhs
    ]

    def below(rank: dict[Expr, int], q: tuple[int, ...], function_first: bool) -> bool:
        def key(f: Expr, counts: tuple[int, ...]) -> tuple[Any, ...]:
            ordered = tuple(counts[i] for i in q)
            if function_first:
                return (sum(counts), rank[f], ordered)
            return (sum(counts), ordered, rank[f])

        return all(key(g, counts) < key(f, lead) for f, lead, g, counts in pairs)

    return any(
        below({f: i for i, f in enumerate(p)}, q, function_first)
        for p in permutations(rhs)
        for q in permutations(range(len(indep)))
        for function_first in (True, False)
    )


def _pde_solved_forms(
    eqs: Sequence[Expr], dep: list[Expr], indep: list[Symbol]
) -> Iterator[dict[Expr, tuple[tuple[int, ...], Expr]]]:
    """The systems solved for one leader per equation, {dependent variable:
    (multi-index of its leader, value of its leader)}, in the order tried.

    The leader of an equation is a derivative (order >= 1) in which the
    equation is linear, the highest ones tried first; different equations
    need leaders of different dependent variables.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> u, v = Function("u")(x, t), Function("v")(x, t)
    >>> next(_pde_solved_forms([u.diff(t) - v.diff(x), v.diff(t) - u.diff(x)], [u, v], [x, t]))
    {u(x, t): ((0, 1), Derivative(v(x, t), x)), v(x, t): ((0, 1), Derivative(u(x, t), x))}
    """

    def candidates(eq: Expr) -> list[Derivative]:
        linear = []
        for d in eq.atoms(Derivative):
            if d.expr in dep:
                p = _polynomial_in(eq, d)
                if p is not None and p.degree() == 1 and not p.coeffs()[0].has(d):
                    linear.append(d)
        return sorted(linear, key=lambda d: (-d.derivative_count, default_sort_key(d)))

    for leaders in product(*(candidates(eq) for eq in eqs)):
        if len({leader.expr for leader in leaders}) == len(leaders):
            yield {
                leader.expr: (_multi_index(leader, indep), solve(eq, leader)[0])
                for eq, leader in zip(eqs, leaders, strict=True)
            }
