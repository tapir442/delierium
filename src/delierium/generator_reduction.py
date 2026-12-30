"""Reduction of an ODE by one generator in canonical coordinates, the induced
generators of the reduced ODE, and which generator to take first (#43; steps
1 and 2 of integration.py)."""

import random
from collections.abc import Sequence
from dataclasses import dataclass
from itertools import pairwise

from sympy import (
    Dummy,
    Expr,
    Matrix,
    S,
    Symbol,
    cancel,
    simplify,
    symbols,
)

from delierium.helpers import (
    numeric_value,
    numerically_zero,
    random_point,
)
from delierium.invariants import canonical_coordinates
from delierium.lie_algebra import LieAlgebra, NotClosedError
from delierium.ode_basics import _solve


@dataclass
class _Level:
    """An ODE w_n = rhs(t, w_0, ..., w_{n-1}) in jet symbols, with symmetries
    (xi, eta) in (t, w_0); reduced: obtained by a reduction of order."""

    t: Symbol
    w: list[Symbol]
    rhs: Expr
    generators: list[tuple[Expr, Expr]]
    reduced: bool = False

    @property
    def order(self) -> int:
        """The order n.

        >>> from sympy import symbols
        >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
        >>> _Level(x, [w0, w1, w2], w1, []).order
        2
        """
        return len(self.w) - 1


def _total(f: Expr, t: Symbol, w: Sequence[Symbol]) -> Expr:
    """The total derivative D_t f on the jet symbols w_0, w_1, ...

    >>> from sympy import symbols
    >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
    >>> _total(x * w0 * w1, x, [w0, w1, w2])
    w0*w1 + w0*w2*x + w1**2*x
    """
    f = S(f)
    return f.diff(t) + sum(b * f.diff(a) for a, b in pairwise(w))


def _prolonged(
    generator: tuple[Expr, Expr], t: Symbol, w: Sequence[Symbol], f: Expr, order: int
) -> Expr:
    """The prolongation of the generator up to order applied to f.

    >>> from sympy import symbols
    >>> x, w0, w1 = symbols("x w0 w1")
    >>> _prolonged((x, w0), x, [w0, w1], w1, 1)  # a scaling leaves y' alone
    0
    """
    xi, eta = S(generator[0]), S(generator[1])
    f = S(f)
    result = xi * f.diff(t) + eta * f.diff(w[0])
    for k in range(1, order + 1):
        eta = cancel(_total(eta, t, w) - w[k] * _total(xi, t, w))
        result += eta * f.diff(w[k])
    return result


def _agrees(e: Expr, f: Expr) -> bool:
    """e == f at four random points (positive values).

    >>> from sympy import symbols, sqrt
    >>> x = symbols("x", positive=True)
    >>> _agrees(sqrt(x**2), x), _agrees(x, 2 * x)
    (True, False)
    """
    rng = random.Random(1)
    variables = sorted(e.free_symbols | f.free_symbols, key=str)
    for _ in range(4):
        point = random_point(variables, rng)
        a, b = numeric_value(e, point), numeric_value(f, point)
        if a is None or b is None or not numerically_zero(a - b, abs(a)):
            return False
    return True


def _in_invariant(e: Expr, t: Symbol, w0: Symbol, r: Expr, invariant: Symbol) -> Expr:
    """e(t, w0, ...), constant on the orbits of the generator, as a function
    of the invariant r(t, w0): r = invariant solved for w0 (or t), locally,
    with the variables positive; if t or w0 remain, they are given a value
    where e is checked not to depend on them.

    >>> from sympy import symbols
    >>> x, w0, r = symbols("x w0 r")
    >>> _in_invariant(w0**2 / x**2 + 1, x, w0, w0 / x, r)
    r**2 + 1
    """
    e = cancel(e)
    if not e.has(t, w0):
        return e
    local = {z: Dummy(str(z), positive=True) for z in (t, w0, invariant)}
    back = {v: k for k, v in local.items()}
    e_local, r_local, invariant_local = (z.xreplace(local) for z in (e, r, invariant))
    coordinates = {local[t], local[w0]}
    for z in (local[w0], local[t]):
        if not r_local.has(z):
            continue
        best = None
        for solution in _solve(r_local - invariant_local, z):
            g = simplify(e_local.subs(z, solution))
            rest = sorted(g.free_symbols & coordinates, key=str)
            if rest:
                for value in (1, 2, 3, S(1) / 2, 5):
                    h = simplify(g.subs(rest[0], value))
                    if h.is_finite is not False and not h.has(*coordinates) and _agrees(g, h):
                        g = h
                        break
                else:
                    continue
            if best is None or g.count_ops() < best.count_ops():
                best = g
        if best is not None:
            return best.xreplace(back)
    raise NotImplementedError(f"{e} not written as a function of {r}")


def _reduce(
    level: _Level, generator: tuple[Expr, Expr], others: Sequence[tuple[Expr, Expr]]
) -> tuple[_Level, Expr, Expr]:
    """The level reduced by the generator, with the others induced, and the
    canonical coordinates r, s (new variable r, w_0 = ds/dr).

    y'' = y'**2 / y by y d/dy: (log y)'' = 0, the translation of x stays:

    >>> from sympy import symbols
    >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
    >>> new, r, s = _reduce(_Level(x, [w0, w1, w2], w1**2 / w0, []), (0, w0), [(1, 0)])
    >>> r, s, new.rhs, new.generators
    (x, log(w0), 0, [(1, 0)])
    """
    t, w, n = level.t, level.w, level.order
    (r,), s = canonical_coordinates(generator, [t, w[0]])
    new_t = Dummy("r")
    v = list(symbols(f"w0:{n}", cls=Dummy))
    dr = _total(r, t, w)
    # w_j in the jet of y, and y^(j+1) in terms of w_j
    derivatives = [cancel(_total(s, t, w) / dr)]
    for _ in range(1, n):
        derivatives.append(cancel(_total(derivatives[-1], t, w) / dr))
    solved: dict[Symbol, Expr] = {}
    for j in range(n - 1):
        solutions = _solve(derivatives[j].subs(solved) - v[j], w[j + 1])
        if not solutions:
            raise NotImplementedError(f"{derivatives[j]} not solved for {w[j + 1]}")
        solved[w[j + 1]] = solutions[0]
    highest = derivatives[-1].subs(w[n], level.rhs).subs(solved)
    rhs = simplify(_in_invariant(highest, t, w[0], r, new_t))
    induced = []
    if n > 1:
        for other in others:
            a = _in_invariant(_prolonged(other, t, w, r, 0), t, w[0], r, new_t)
            b = _prolonged(other, t, w, derivatives[0], 1).subs(w[1], solved[w[1]])
            b = _in_invariant(simplify(b), t, w[0], r, new_t)
            induced.append((simplify(a), simplify(b)))
    return _Level(new_t, v, rhs, _independent(induced, new_t, v[0]), reduced=True), r, s


def _independent(
    generators: Sequence[tuple[Expr, Expr]], t: Symbol, w0: Symbol
) -> list[tuple[Expr, Expr]]:
    """The generators without those that are linear combinations (over
    the numbers) of the ones before, checked at random points.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _independent([(1, 0), (0, 0), (2, 0), (x, y)], x, y)
    [(1, 0), (x, y)]
    """
    rng = random.Random(2)
    points = [random_point([t, w0], rng) for _ in range(6)]
    chosen: list[tuple[Expr, Expr]] = []
    rows: list[list[Expr]] = []
    for g in generators:
        # subs, not xreplace: a number for the variable of a derivative (psi'(x))
        row = [S(c).subs(p) for p in points for c in g]
        if _rank(Matrix([*rows, row])) > len(rows):
            chosen.append(g)
            rows.append(row)
    return chosen


def _rank(m: Matrix) -> int:
    """The rank of m, with simplify; without where that fails (nan at a
    point, integers too large to print), 0 where both fail: the generator
    is then left out, which loses a solution but gives no wrong one.

    >>> _rank(Matrix([[1, 2], [2, 4]]))
    1
    """
    for simplified in (True, False):
        try:
            return m.rank(simplify=simplified)
        except (TypeError, ValueError):
            continue
    return 0


def _common_eigenvectors(matrices: Sequence[Matrix], n: int) -> list[Matrix]:
    """Bases (columns) of the spaces of the vectors a with a^T M = lambda_M a^T
    for every matrix M, lambda_M real.

    >>> from sympy import Matrix
    >>> _common_eigenvectors([Matrix([[0, 0], [1, 0]]), Matrix([[-1, 0], [0, 0]])], 2)
    [Matrix([
    [1],
    [0]])]
    """
    spaces = [Matrix.eye(n)]
    for m in matrices:
        new = []
        for value, _, vectors in m.T.eigenvects():
            if value.is_real is False:
                continue
            eigenspace = Matrix.hstack(*vectors)
            for space in spaces:
                null = Matrix.hstack(space, -eigenspace).nullspace()
                columns = (
                    Matrix.hstack(*[space * u[: space.cols, :] for u in null]).columnspace()
                    if null
                    else []
                )
                if columns:
                    new.append(Matrix.hstack(*columns))
        spaces = new
        if not spaces:
            break
    return spaces


def _choices(
    generators: Sequence[tuple[Expr, Expr]], t: Symbol, w0: Symbol
) -> list[tuple[tuple[Expr, Expr], list[tuple[Expr, Expr]]]]:
    """(X, the generators inducing symmetries of the ODE reduced by X), best
    first (see the module docstring).

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _choices([(x, y), (1, 0)], x, y)[0]
    ((1, 0), [(x, y)])
    """
    n = len(generators)
    candidates: list[tuple[tuple[Expr, Expr], list[tuple[Expr, Expr]]]] = []
    try:
        c = LieAlgebra([list(g) for g in generators], [t, w0]).structure_constants
    except NotClosedError:
        c = None
    if c is not None:
        # X spanning a common eigenvector of all ad X_j: [X_j, X] is a multiple
        # of X, so every generator induces a symmetry of the reduced ODE
        ads = [Matrix(n, n, lambda i, k, j=j: c[j][i][k]) for j in range(n)]
        for space in _common_eigenvectors(ads, n):
            for col in range(space.cols):
                a = space[:, col]
                X = (
                    simplify(sum(a[i] * S(generators[i][0]) for i in range(n))),
                    simplify(sum(a[i] * S(generators[i][1]) for i in range(n))),
                )
                candidates.append((X, _complement(a, generators)))
    if not candidates:
        # no common eigenvector (or no algebra): each generator X_i with those
        # X_j that normalize it, [X_i, X_j] a multiple of X_i
        for i, X in enumerate(generators):
            normalizer = [
                g
                for j, g in enumerate(generators)
                if j != i and c is not None and all(c[i][j][k] == 0 for k in range(n) if k != i)
            ]
            candidates.append((X, normalizer))
    # most induced symmetries first, then X without a component along t
    # (no new independent variable), then the simplest
    return sorted(
        candidates,
        key=lambda cand: (
            -len(cand[1]),
            S(cand[0][0]) != 0,
            sum(S(e).count_ops() for e in cand[0]),
        ),
    )


def _complement(a: Matrix, generators: Sequence[tuple[Expr, Expr]]) -> list[tuple[Expr, Expr]]:
    """Generators that extend a to a basis.

    >>> from sympy import Matrix, symbols
    >>> x, y = symbols("x y")
    >>> _complement(Matrix([1, 1]), [(1, 0), (0, 1)])
    [(1, 0)]
    """
    n = len(generators)
    rows = [list(a)]
    chosen = []
    for i, g in enumerate(generators):
        unit = [int(i == j) for j in range(n)]
        if Matrix([*rows, unit]).rank() > len(rows):
            rows.append(unit)
            chosen.append(g)
    return chosen
