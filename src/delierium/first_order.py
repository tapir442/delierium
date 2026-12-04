"""Lie point symmetries of first-order ODEs and systems of them inherited
from the second-order equations obtained by differentiation (#158).

The determining equation of y' = f(x, y) does not split: its symmetry
algebra is infinite and there is no systematic way to a finite set of
useful generators. Sinkala (Symmetry 15 (2023) 2198, doi:
10.3390/sym15122198) takes the symmetries of the associated second-order
equation D_x (y' - f) = 0, whose algebra is finite (at most 8 for a scalar
ODE), and keeps the constant linear combinations that the first-order
equation admits; brackets of these are symmetries too, and give more.
"""

import random
from collections.abc import Iterable, Sequence
from typing import cast

from sympy import (
    Expr,
    Function,
    Matrix,
    Pow,
    Rational,
    Symbol,
    cancel,
    factor_terms,
    simplify,
    sympify,
)
from sympy.polys.matrices import DomainMatrix

from delierium.determining import verify_symmetries
from delierium.infinitesimals import Variables, checked_arguments, order, plain_symbol
from delierium.lie_algebra import (
    VectorField,
    _exponentials_as_powers,
    _RationalAtPoints,
    _values_at_points,
)
from delierium.symmetries import LieSymmetries

__all__ = ["inherited_symmetries"]

Generator = tuple[Expr, ...]


def inherited_symmetries(
    equations: Expr | Iterable[Expr],
    dependent: Variables,
    independent: Variables,
    max_generators: int = 12,
    timeout: float | None = None,
) -> list[Generator]:
    """Symmetries of a first-order ODE or a system of first-order ODEs
    (equations = 0) found among those of the second-order equations
    obtained by differentiation (Sinkala's method), then closed under
    brackets up to max_generators: linearly independent generators, tuples
    with one component per coordinate (the independent variable, then the
    dependent ones as symbols). Not all symmetries (there are infinitely
    many), and possibly none. timeout limits the Janet basis of the
    second-order equations (LimitExceededError).

    Sinkala, Example 1: y' = x - y inherits six of the eight symmetries of
    y'' + y' - 1 = 0 (the paper finds two):

    >>> from sympy import Function, Symbol
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> for g in inherited_symmetries(y.diff(x) - x + y, y, x):
    ...     print(g)
    (1, 1)
    (0, -x + y + 1)
    (0, exp(-x))
    ((-x + y + 1)*exp(x), (-x + y + 1)*exp(x))
    (exp(-x), (x - y)*exp(-x))
    (x - y, x**2 - 2*x*y + y**2)
    """
    eqs, dep, indep = checked_arguments(equations, dependent, independent)
    if len(indep) != 1:
        raise ValueError("ODEs only: one independent variable")
    x = indep[0]
    if any(order(e, dep, indep)[0] != 1 for e in eqs):
        raise ValueError("first-order equations only")
    coordinates = [x, *(plain_symbol(d) for d in dep)]
    second = LieSymmetries([e.diff(x) for e in eqs], dep, indep, timeout=timeout)
    candidates = second.generators()
    generators = _admitted(eqs, dep, indep, candidates, coordinates)
    return _closed_under_brackets(generators, coordinates, max_generators)


def _admitted(
    eqs: list[Expr],
    dep: list[Expr],
    indep: list[Symbol],
    candidates: Sequence[Generator],
    coordinates: list[Symbol],
) -> list[Generator]:
    """The combinations of the candidates with constant coefficients that
    the equations admit (a basis of them).

    >>> from sympy import Function, Symbol, exp
    >>> x, Y = Symbol("x"), Symbol("y")
    >>> y = Function("y")(x)
    >>> _admitted([y.diff(x) - y], [y], [x], [(1, 0), (0, Y), (0, x)], [x, Y])
    [(1, 0), (0, y)]
    """
    if not candidates:
        return []
    residues = [r.residues for r in verify_symmetries(eqs, dep, indep, candidates)]
    rows = [[r[k] for r in residues] for k in range(len(residues[0]))]
    result = []
    for delta in _constant_null_space(rows, coordinates):
        g = tuple(
            simplify(sum((d * c[m] for d, c in zip(delta, candidates, strict=True)), sympify(0)))
            for m in range(len(coordinates))
        )
        if any(c != 0 for c in g) and verify_symmetries(eqs, dep, indep, [g])[0]:
            result.append(_normalized(g))
    return result


def _normalized(g: Generator) -> Generator:
    """g without the rational content of its first nonzero component (the
    numbers left from the solver and the null space), that one positive.

    >>> from sympy import Rational, symbols
    >>> x, y = symbols("x y")
    >>> _normalized((0, -Rational(14, 5) * x, Rational(7, 5) * y))
    (0, x, -y/2)
    """
    first = next(c for c in g if c != 0)
    content = first.as_content_primitive()[0]
    if first.could_extract_minus_sign():
        content = -content
    return tuple(factor_terms(cancel(c / content)) for c in g)


def _closed_under_brackets(
    generators: list[Generator], coordinates: list[Symbol], max_generators: int
) -> list[Generator]:
    """generators and the brackets of them that are not in their span (over
    the constants), repeated until there are none or max_generators.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _closed_under_brackets([(1, 0), (0, x**2)], [x, y], 5)
    [(1, 0), (0, x**2), (0, 2*x), (0, 2)]
    """
    result = list(generators)
    done = 0
    while done < len(result) and len(result) < max_generators:
        new = VectorField(result[done], coordinates)
        for g in result[:done]:
            c = tuple(VectorField(g, coordinates).commutator(new).coefficients)
            if any(e != 0 for e in c) and not _in_span(c, result, coordinates):
                result.append(c)
                if len(result) == max_generators:
                    break
        done += 1
    return result


def _in_span(v: Generator, generators: list[Generator], coordinates: list[Symbol]) -> bool:
    """Whether v is a combination of the generators with constant
    coefficients.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _in_span((2, x), [(1, 0), (0, x)], [x, y]), _in_span((x, 0), [(1, 0)], [x, y])
    (True, False)
    """
    rows = [[g[m] for g in generators] + [v[m]] for m in range(len(coordinates))]
    return any(delta[-1] != 0 for delta in _constant_null_space(rows, coordinates))


def _constant_null_space(rows: list[list[Expr]], coordinates: list[Symbol]) -> list[list[Expr]]:
    """A basis of the constant vectors delta with sum_j delta_j rows[k][j] =
    0 for every k, identically in the coordinates: from random points, sin,
    exp, ... of the coordinates written rationally (_RationalAtPoints), the
    numbers left (sin(5/3)) as random rationals. A relation this misses or
    invents is caught by the callers' exact checks.

    >>> from sympy import symbols, exp
    >>> x, y = symbols("x y")
    >>> _constant_null_space([[x, 2 * x, exp(x)]], [x, y])
    [[-2, 1, 0]]
    """
    n = len(rows[0])
    rational = _RationalAtPoints(coordinates)
    converted = [[rational(sympify(c)) for c in row] for row in rows]
    variables = list(coordinates) + sorted(rational.symbols.values(), key=str)
    values = _values_at_points(converted, variables, n + 2)
    if values is None:
        return []
    A, back = _exponentials_as_powers(Matrix(values))
    transcendental = [
        e
        for e in A.atoms(Function, Pow)
        if isinstance(e, Function) or not cast(Pow, e).exp.is_Integer
    ]
    rng = random.Random(len(back) + len(transcendental))
    A = A.xreplace(
        {d: Rational(rng.randint(2, 97), rng.randint(2, 97)) for d in [*back, *transcendental]}
    )
    try:
        basis = DomainMatrix.from_Matrix(A).to_field().nullspace().to_Matrix()
    except Exception:  # pylint: disable=broad-exception-caught  # a domain SymPy cannot build
        return []
    return [[cancel(basis[i, j]) for j in range(n)] for i in range(basis.rows)]
