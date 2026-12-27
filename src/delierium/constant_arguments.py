"""Second-order ODEs F(u, v, ...) = 0 with an arbitrary function F whose
arguments u, v, ... of (x, y, y', y'') are constant on the solutions
(Polyanin-Zaitsev 2.9.5, 2.9.6, #276).

du/dx = 0 is an ODE of order three without F. Where d/dx of the ODE vanishes
on it, the solutions of the ODE are the solutions of du/dx = 0 with a relation
between their three constants (Clairaut's equation is the first-order case).

The three-parameter solutions are taken from the first of these that is
solved without integrals and without I, else from the first that is solved:

* three arguments: y' and y'' eliminated from u = C1, v = C2,
* du/dx = 0 as an ODE of order three,
* u = C1 as an ODE of order two,
* two arguments: y'' eliminated from u = C1, v = C2, an ODE of order one.

Singular solutions are not returned.
"""

from collections.abc import Callable, Iterator, Sequence
from itertools import combinations, pairwise
from typing import NamedTuple

from sympy import (
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    I,
    Integral,
    Symbol,
    cancel,
    powsimp,
    simplify,
    solve,
    symbols,
)
from sympy.core.function import AppliedUndef

from delierium.kernel_factors import _vanishes

type Integrate = Callable[[Expr, Expr], list[Eq]]


class Family(NamedTuple):
    """Curves solution = 0 in x and w0 (for y), with constants; relation = 0
    between the constants makes them solutions."""

    solution: Expr
    relation: Expr
    constants: tuple[Symbol, ...]


def _total(e: Expr, x: Symbol, w: Sequence[Symbol]) -> Expr:
    """de/dx for w = (y, y', ..., y^(n)), e free of the last one.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q")
    >>> _total(x * p - y, x, (y, p, q))
    q*x
    """
    return e.diff(x) + sum(b * e.diff(a) for a, b in pairwise(w))


def _arguments(equation: Expr, w: Sequence[Symbol]) -> list[Expr]:
    """The arguments of arbitrary functions with y'' = w[-1], in a fixed order.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q")
    >>> _arguments(Function("F")(x * q, x * p - y, x * q - p), (y, p, q))
    [q*x, -p + q*x]
    """
    functions = sorted(equation.atoms(AppliedUndef), key=str)
    arguments = [a for f in functions for a in f.args if a.has(w[-1])]
    return sorted(dict.fromkeys(arguments), key=arguments.index)


def _constant_on(equation: Expr, u: Expr, x: Symbol, w: Sequence[Symbol]) -> Expr | None:
    """y''' from du/dx = 0 if the equation is constant there too, else None.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q")
    >>> F = Function("F")
    >>> _constant_on(F(x * q, x**2 * q - x * p + y), x * q, x, (y, p, q))
    -q/x
    >>> _constant_on(F(x * q, x * p - y), x * q, x, (y, p, q))
    """
    r = Dummy("r")
    jet = (*w, r)
    third = cancel(-_total(u, x, w) / u.diff(w[-1]))
    change = _total(equation, x, jet).doit().subs(r, third)
    return simplify(third) if _vanishes([change]) or simplify(change) == 0 else None


def _eliminated(
    equation: Expr, arguments: Sequence[Expr], w: Sequence[Symbol], constants: Sequence[Symbol]
) -> Expr | None:
    """The equation with y' and y'' from u = C1, v = C2 for two of three or
    more arguments; None without a unique root.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, a, b = symbols("x y p q a b")
    >>> u = [q, x * q - p, 2 * y * q - p**2]
    >>> _eliminated(Function("F")(*u), u, (y, p, q), (a, b))
    F(a, b, 2*a*y - (a*x - b)**2)
    """
    if len(arguments) < 3:
        return None
    for u, v in combinations(arguments, 2):
        try:
            roots = solve([u - constants[0], v - constants[1]], w[1:], dict=True)
        except NotImplementedError:
            continue
        if len(roots) == 1 and set(roots[0]) == set(w[1:]):
            relation = _in_arguments(equation.subs(roots[0]), simplify)
            if not relation.has(*w[1:]):
                return relation
    return None


def _in_arguments(e: Expr, short: Callable[[Expr], Expr]) -> Expr:
    """short applied to the arguments of the arbitrary functions of e.

    >>> from sympy import Function, factor, symbols
    >>> x = symbols("x")
    >>> _in_arguments(x**2 + x + Function("f")(x**2 + x), factor)
    x**2 + x + f(x*(x + 1))
    """
    return e.replace(
        lambda f: isinstance(f, AppliedUndef), lambda f: f.func(*(short(a) for a in f.args))
    )


def _on_curves(
    equation: Expr, solution: Expr, x: Symbol, w: Sequence[Symbol], constants: Sequence[Symbol]
) -> Expr | None:
    """The equation on the curves solution(x, y, constants) = 0, in the
    constants only; None if x and y do not cancel.

    >>> from sympy import symbols
    >>> x, y, p, q, a, b, c = symbols("x y p q a b c")
    >>> _on_curves(x * q - p + q**2, a * x**2 + b * x + c - y, x, (y, p, q), (a, b, c))
    4*a**2 - b
    """
    slope = cancel(-solution.diff(x) / solution.diff(w[0]))
    second = slope.diff(x) + slope.diff(w[0]) * slope
    on_curves = equation.subs(w[2], second).subs(w[1], slope)
    for v in (w[0], x, *reversed(constants)):
        try:
            roots = solve(solution, v)
        except NotImplementedError:
            continue
        # y**2 = ...: only one of the branches is needed, the constants are the same
        if roots and not roots[0].has(Integral):
            reduced = _in_arguments(on_curves.subs(v, roots[-1]).doit(), _short)
            if reduced.has(x, w[0]):
                reduced = _short(reduced)
            if not reduced.has(x, w[0]):
                return reduced
    return None


def _short(e: Expr) -> Expr:
    """e simplified, with or without expansion first: where more variables
    cancel.

    >>> from sympy import exp, symbols
    >>> x, a = symbols("x a")
    >>> _short(a * exp(x) * exp(-x) + x * (x + 1) - x**2 - x)
    a
    """
    return min(simplify(powsimp(e.expand())), simplify(e), key=lambda s: len(s.free_symbols))


def _solved(family: Family) -> Expr | None:
    """The solution with one constant replaced by the relation: solved for a
    constant outside the arbitrary functions, else a constant of the relation
    from the solution, which then is F(C1, t(x, y, C2)) = 0. None if neither
    is possible.

    >>> from sympy import Function, symbols
    >>> x, y, a, b, c = symbols("x y a b c")
    >>> f, F = Function("f"), Function("F")
    >>> _solved(Family(a * x**2 + b * x + c - y, f(a) - b, (a, b, c)))
    a*x**2 + c + x*f(a) - y
    >>> _solved(Family(a * x**2 + b * x + c - y, F(a, c), (a, b, c)))
    F(a, -a*x**2 - b*x + y)
    """
    solution, relation, constants = family
    functions = relation.atoms(AppliedUndef, Derivative)
    outside = relation.xreplace({f: Dummy() for f in functions})
    for c in constants:
        if outside.has(c) and not any(f.has(c) for f in functions):
            slope = relation.diff(c)
            if not slope.has(c):
                return solution.subs(c, c - relation / slope).expand()
    for c in reversed(constants):
        if relation.has(c):
            try:
                roots = solve(solution, c)
            except NotImplementedError:
                continue
            if roots:
                return relation.subs(c, roots[0])
    return None


def _families(
    equation: Expr,
    third: Expr,
    x: Symbol,
    w: Sequence[Symbol],
    integrate: Integrate,
) -> Iterator[Family]:
    """The curves on which the arguments are constant, by the ways in the
    module docstring; third is the third derivative on them."""
    y = Function("y")(x)  # pylint: disable=not-callable
    derivatives = {v: y.diff(x, k) if k else y for k, v in enumerate(w)}
    K, L = symbols("K L", cls=Dummy)
    arguments = _arguments(equation, w)
    odes: list[tuple[Expr, tuple[Symbol, ...]]] = [(y.diff(x, 3) - third.subs(derivatives), ())]
    odes += [(u.subs(derivatives) - K, (K,)) for u in arguments]
    for u, v in combinations(arguments, 2):
        second = solve(u - K, w[2])
        if len(second) == 1:
            odes.append((simplify(v.subs(w[2], second[0]) - L).subs(derivatives), (K, L)))
    for ode, known in odes:
        for solution in integrate(ode, y):
            curve = (solution.lhs - solution.rhs).subs(y, w[0])
            if curve.has(I) and curve.diff(w[0]).has(w[0]):
                # circles in x + I y: simplify may not end on them
                continue
            constants = known + tuple(
                sorted(curve.free_symbols - {x, w[0], *known} - equation.free_symbols, key=str)
            )
            relation = _on_curves(equation, curve, x, w, constants)
            if len(constants) == 3 and relation is not None:
                yield Family(curve, relation, constants)
                break


def constant_solution(
    equation: Expr, x: Symbol, w: Sequence[Symbol], names: Sequence[Symbol], integrate: Integrate
) -> Expr | None:
    """The general solution (an expression in x, w[0] and the constants names
    that is 0) of a second-order ODE with arguments of arbitrary functions
    that are constant on the solutions; None for another ODE or if not solved.

    w = (y, y', y''); integrate(ode, y(x)) returns solutions of an ODE
    without the arbitrary functions, [] if there are none.

    >>> from sympy import Function, symbols
    >>> from delierium import integrate_ode
    >>> x, y, p, q, a, b = symbols("x y p q a b")
    >>> F = Function("F")
    >>> solve_ode = lambda ode, z: integrate_ode(ode, z, x)
    >>> constant_solution(F(x * q, x**2 * q - x * p + y), x, (y, p, q), (a, b), solve_ode)
    F(b, -a*x - b*x*log(x) + y)
    """
    arguments = _arguments(equation, w)
    thirds = (_constant_on(equation, u, x, w) for u in arguments)
    third = next((t for t in thirds if t is not None), None)
    if third is None:
        return None
    if (relation := _eliminated(equation, arguments, w, names)) is not None:
        return relation
    found = []
    for family in _families(equation, third, x, w, integrate):
        found.append(family)
        if not family.solution.has(Integral, I):
            break
    for family in sorted(found, key=lambda f: (f.solution.has(Integral), f.solution.has(I))):
        if (solution := _solved(family)) is None:
            continue
        present = [c for c in family.constants if solution.has(c)]
        if len(present) == 2:
            return solution.xreplace(dict(zip(present, names, strict=True)))
    return None
