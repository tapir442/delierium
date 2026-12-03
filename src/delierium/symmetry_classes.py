"""The symmetry class of a second or third order ODE (#12): Schwarz,
Algorithmic Lie Theory for Solving Ordinary Differential Equations,
Theorems 5.8, 5.9 (order 2), 5.13, 5.14 (order 3) and 5.16, 5.17 (linearizable
order 3).

Schwarz reads the class off the type of the Janet basis of the determining
equations, the Lie algebra and the systems of imprimitivity. Here the same
distinctions come from invariants of the symmetry algebra computed from the
Janet basis without solving it: the dimension, the Lie algebra type, the
rank of the generators (one or two independent directions), the rank of the
derived algebra and the number of systems of imprimitivity. These separate
all classes of the theorems; for each, the canonical group of Schwarz's
listing gives the values used below (tests/test_symmetry_classes.py checks
them).

The 1-jets of a basis of the algebra at a generic point (x, y) are the
normal forms of xi, eta and their first derivatives modulo the Janet basis:
the basis element X_k has the k-th parametric derivative 1 at (x, y), the
others 0. A system of imprimitivity, a family of curves y' = omega(x, y)
permuted by the group, satisfies X(omega) = eta_x + (eta_y - xi_x) omega -
xi_y omega**2 for every X; where sum a_k X_k = 0 at (x, y), the right-hand
sides give the binary quadratic form sum a_k (eta_x q**2 + (eta_y - xi_x) p q
- xi_y p**2) in omega = p/q, whose distinct roots (in P^1) are the systems of
imprimitivity; if it vanishes identically, there is a one-parameter family of
them (g24, S^3_{3,10}).
"""

from collections.abc import Sequence
from functools import reduce
from typing import TYPE_CHECKING

from sympy import Matrix, Poly, Symbol, cancel, discriminant, eye, simplify, symbols

from delierium.lie_algebra import LieAlgebra, _derivative_key, _normal_forms

if TYPE_CHECKING:
    from delierium.janet_basis import JanetBasis

__all__ = ["symmetry_class"]

OneJet = tuple[Matrix, Matrix]  # values (xi, eta) and the Jacobian [[xi_x, xi_y], [eta_x, eta_y]]

# (order, dimension) -> class where the dimension alone decides
_BY_DIMENSION = {(2, 0): "trivial", (2, 1): "S^2_1", (2, 8): "S^2_8"}
_BY_DIMENSION |= {(3, 0): "trivial", (3, 1): "S^3_1", (3, 6): "S^3_6", (3, 7): "S^3_7"}


def symmetry_class(
    order: int,
    algebra: LieAlgebra,
    jets: Sequence[OneJet] | None = None,
    coordinates: Sequence[Symbol] | None = None,
) -> str:
    """Schwarz's symmetry class of a second or third order ODE with the
    symmetry algebra algebra: "trivial", "S^2_1", "S^2_{2,1}", ...,
    "S^3_{5,2}", "S^3_7". The parameters of S^2_{3,3}(c), S^3_{3,3}(c),
    S^3_{3,9}(c), S^3_{4,3}(c) and S^3_{5,2}(a) are not given.

    jets: the 1-jets of the basis of algebra at a generic point (see the
    module docstring), by default from the generators of algebra in its
    coordinates (two). LieSymmetries.symmetry_class() takes them from the
    Janet basis.

    The canonical group g13 of S^2_{3,2} (and S^3_{3,2}): sl(2) with one
    system of imprimitivity, x = const:

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> g13 = LieAlgebra([[1, 0], [2 * x, y], [x**2, x * y]], [x, y])
    >>> symmetry_class(2, g13)
    'S^2_{3,2}'

    g10 has two, x = const and y = const:

    >>> symmetry_class(2, LieAlgebra([[1, 1], [x, y], [x**2, y**2]], [x, y]))
    'S^2_{3,1}'
    """
    if order not in (2, 3):
        raise ValueError(f"symmetry classes for orders 2 and 3 only, not {order}")
    dim = algebra.dimension
    if (order, dim) in _BY_DIMENSION:
        return _BY_DIMENSION[order, dim]
    if jets is None:
        jets = _jets_of_generators(algebra, coordinates or algebra.coordinates)
    name = algebra.type().name if dim <= 4 else None  # type: ignore[union-attr]
    invariants = _Invariants(algebra, jets)
    result = (_order_2 if order == 2 else _order_3)(dim, name, invariants)
    if result is None:
        raise ValueError(
            f"no symmetry class of order {order}: dimension {dim}, type {name}, "
            f"rank {invariants.rank}"
        )
    return result


class _Invariants:  # pylint: disable=too-few-public-methods
    """The invariants that separate the classes, each computed on demand."""

    def __init__(self, algebra: LieAlgebra, jets: Sequence[OneJet]) -> None:
        self.algebra, self.jets = algebra, list(jets)
        self.rank = _rank([v for v, _ in self.jets])

    def imprimitivity(self) -> int | None:
        """The number of systems of imprimitivity, None for a one-parameter
        family."""
        return _imprimitivity(self.jets)

    def derived_rank(self) -> int:
        """The rank of the derived algebra (its values at the point)."""
        brackets = [
            J_i * v_j - J_j * v_i
            for k, (v_i, J_i) in enumerate(self.jets)
            for v_j, J_j in self.jets[k + 1 :]
        ]
        return _rank(brackets)

    def repeated_eigenvalue(self) -> bool:
        """Whether ad of a generic element on the derived algebra has a
        repeated eigenvalue (S^3_{5,1}: 0, 0, 1; S^3_{5,2}(a): 0, 1, a)."""
        return _repeated_eigenvalue(self.algebra)


def _order_2(dim: int, name: str | None, inv: _Invariants) -> str | None:
    """Theorem 5.9: the class from the dimension, the name of the algebra
    and, for l3,1, the number of systems of imprimitivity.

    >>> _order_2(2, "l2,2", None), _order_2(2, "l2,1", None)  # inv not needed
    ('S^2_{2,1}', 'S^2_{2,2}')
    """
    if dim == 2:
        return "S^2_{2,1}" if name == "l2,2" else "S^2_{2,2}"
    if dim == 3:
        if name == "l3,1":
            return "S^2_{3,1}" if inv.imprimitivity() == 2 else "S^2_{3,2}"
        return {"l3,2": "S^2_{3,3}", "l3,3": "S^2_{3,4}"}.get(name or "")
    return None


_FOUR = {"l4,10": "S^3_{4,1}", "l4,1": "S^3_{4,2}", "l4,5": "S^3_{4,3}", "l4,4": "S^3_{4,4}"}


def _order_3(dim: int, name: str | None, inv: _Invariants) -> str | None:
    """Theorems 5.14 and 5.17."""
    if dim == 2:
        # rank 2: g26, g25; rank 1: g15 (r = 2), g4
        return {
            (2, True): "S^3_{2,1}",
            (2, False): "S^3_{2,2}",
            (1, True): "S^3_{2,4}",
            (1, False): "S^3_{2,3}",
        }[inv.rank, name == "l2,2"]
    if dim == 3:
        return _order_3_dimension_3(name, inv)
    if dim == 4:  # rank 1: g16 (r = 3), linearizable
        return "S^3_{4,5}" if inv.rank == 1 else _FOUR.get(name or "")
    if dim == 5:
        return "S^3_{5,1}" if inv.repeated_eigenvalue() else "S^3_{5,2}"
    return None


def _order_3_dimension_3(name: str | None, inv: _Invariants) -> str | None:
    """The three-parameter classes of Theorem 5.14."""
    if name == "l3,5":
        return "S^3_{3,6}"
    if name == "l3,3":
        return "S^3_{3,4}" if inv.derived_rank() == 2 else "S^3_{3,7}"
    systems = inv.imprimitivity()
    if name == "l3,1":
        return "S^3_{3,1}" if systems == 2 else "S^3_{3,2}"
    if name == "l3,2":
        return {None: "S^3_{3,10}", 2: "S^3_{3,3}", 1: "S^3_{3,9}"}.get(systems)
    if name == "l3,4":
        return "S^3_{3,5}" if systems == 2 else "S^3_{3,8}"
    return None


def _rank(columns: list[Matrix]) -> int:
    """The rank of the vectors over the rational functions.

    >>> from sympy import Matrix, symbols
    >>> x = symbols("x")
    >>> _rank([Matrix([1, x]), Matrix([x, x**2])]), _rank([])
    (1, 0)
    """
    if not columns:
        return 0
    return Matrix.hstack(*columns).applyfunc(cancel).rank(simplify=True)


def _imprimitivity(jets: list[OneJet]) -> int | None:
    """The number of distinct roots in P^1 of the common factor of the
    quadratic forms of the pointwise relations, None if they all vanish.

    >>> from sympy import Matrix, symbols
    >>> x, y = symbols("x y")
    >>> # d/dx, d/dy, x d/dx + c y d/dy (g7): x = const and y = const
    >>> g7 = [(Matrix([1, 0]), Matrix.zeros(2)), (Matrix([0, 1]), Matrix.zeros(2))]
    >>> _imprimitivity(g7 + [(Matrix([x, 3 * y]), Matrix([[1, 0], [0, 3]]))])
    2
    >>> _imprimitivity(g7 + [(Matrix([x, y]), Matrix([[1, 0], [0, 1]]))]) is None
    True
    """
    p, q = symbols("p q")
    relations = Matrix.hstack(*[v for v, _ in jets]).applyfunc(cancel).nullspace(simplify=True)
    forms = []
    for a in relations:
        form = sum(
            a[k] * (J[1, 0] * q**2 + (J[1, 1] - J[0, 0]) * p * q - J[0, 1] * p**2)
            for k, (_, J) in enumerate(jets)
        )
        form = cancel(form)
        if simplify(form) != 0:
            forms.append(form)
    if not forms:
        return None
    common = reduce(Poly.gcd, [Poly(f, p, q) for f in forms])
    degree = common.total_degree()
    if degree < 2:
        return degree
    a, b, c_ = (common.coeff_monomial(m) for m in (p**2, p * q, q**2))
    return 1 if simplify(b**2 - 4 * a * c_) == 0 else 2


def _repeated_eigenvalue(algebra: LieAlgebra) -> bool:
    """Whether ad of a generic element, restricted to the derived algebra,
    has a repeated eigenvalue.

    >>> from sympy import exp, symbols
    >>> u, v = symbols("x y")
    >>> s51 = LieAlgebra([[0, 1], [0, u], [0, exp(u)], [0, v], [1, 0]], [u, v])
    >>> s52 = LieAlgebra([[0, 1], [0, exp(u)], [0, exp(2 * u)], [0, v], [1, 0]], [u, v])
    >>> _repeated_eigenvalue(s51), _repeated_eigenvalue(s52)
    (True, False)
    """
    dim, c = algebra.dimension, algebra.structure_constants
    g = eye(dim)
    derived = algebra._span_of_brackets(g, g)  # pylint: disable=protected-access
    weights = [2 * k + 3 for k in range(dim)]  # a generic element sum w_i X_i
    ad = Matrix(dim, dim, lambda k, j: sum(weights[i] * c[i][j][k] for i in range(dim)))
    solution, _ = derived.T.gauss_jordan_solve(ad * derived.T)
    t = Symbol("t")
    polynomial = Poly(solution.applyfunc(cancel).charpoly(t).as_expr(), t)
    if polynomial.degree() < 2:
        return False
    return bool(simplify(discriminant(polynomial)) == 0)


def _jets_of_generators(algebra: LieAlgebra, coordinates: Sequence[Symbol]) -> list[OneJet]:
    """The values and Jacobians of the generators of algebra in two
    coordinates.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _jets_of_generators(LieAlgebra([[x, y]], [x, y]), [x, y])
    [(Matrix([
    [x],
    [y]]), Matrix([
    [1, 0],
    [0, 1]]))]
    """
    if len(coordinates) != 2:
        raise ValueError("symmetry classes are for one independent and one dependent variable")
    x, y = coordinates
    result = []
    for g in algebra.generators:
        xi, eta = g.coefficients
        result.append(
            (Matrix([xi, eta]), Matrix([[xi.diff(x), xi.diff(y)], [eta.diff(x), eta.diff(y)]]))
        )
    return result


def jets_from_janet_basis(janet: "JanetBasis") -> list[OneJet]:
    """The 1-jets at the generic point of the basis of
    LieAlgebra.from_janet_basis(janet): the normal forms of xi, eta and their
    first derivatives in the parametric derivatives.

    >>> from sympy import Function, diff, symbols
    >>> from delierium.janet_basis import JanetBasis
    >>> x, y = symbols("x y")
    >>> xi, eta = Function("xi")(x, y), Function("eta")(x, y)
    >>> # d/dx and x d/dx + y d/dy: xi_y = 0, xi_x = eta/y, eta_x = 0, eta_y = eta/y
    >>> janet = JanetBasis([eta - y * diff(xi, x), diff(xi, y), diff(xi, x, 2)], [xi, eta], [x, y])
    >>> janet.parametric_derivatives()
    [xi(x, y), eta(x, y)]
    >>> [(v.T, J) for v, J in jets_from_janet_basis(janet)][1]
    (Matrix([[0, 1]]), Matrix([
    [1/y, 0],
    [  0, 1/y]]))
    """
    functions, coordinates = list(janet.context.dependent), list(janet.context.independent)
    if len(functions) != 2 or len(coordinates) != 2:
        raise ValueError("symmetry classes are for one independent and one dependent variable")
    parametric = janet.parametric_derivatives()
    if parametric is None:
        raise ValueError("infinitely many parametric derivatives: no finite Lie algebra")
    keys = [_derivative_key(e, functions, coordinates) for e in parametric]
    forms = _normal_forms(janet, keys, [(0, 0), (1, 0), (0, 1)])
    result = []
    for k in range(len(keys)):
        value = Matrix([forms[a, (0, 0)][k] for a in range(2)])
        jacobian = Matrix([[forms[a, (1, 0)][k], forms[a, (0, 1)][k]] for a in range(2)])
        result.append((value, jacobian))
    return result
