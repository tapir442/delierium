"""lie_symmetries: the Lie point symmetries of a differential equation in one
call, from the determining equations to the dimension and structure of the
symmetry algebra (#10). The low-level functions it combines stay available:
overdetermined_system_ode/pde, determining_janet_basis, symmetry_algebra,
verify_symmetries."""

from collections.abc import Iterable, Sequence
from functools import cached_property
from typing import Any

from sympy import Basic, Expr, ode_order, oo

from delierium.infinitesimals import (
    Variables,
    VerificationResult,
    convert_to_iterable,
    determining_system,
    initials,
    verify_symmetries,
)
from delierium.janet_basis import JanetBasis
from delierium.lie_algebra import LieAlgebra
from delierium.matrix_order import Mgrevlex, WeightFunction
from delierium.solve import Step, default_steps, solve_determining_equations
from delierium.symmetry_classes import jets_from_janet_basis, symmetry_class

__all__ = ["LieSymmetries", "lie_symmetries"]


class LieSymmetries:  # pylint: disable=too-many-instance-attributes
    """The Lie point symmetries of a scalar ODE, a system of ODEs or a scalar
    PDE; see lie_symmetries. Everything is computed on first access.

    equations, dependent, independent: as given (lists)
    determining_equations: the linear determining equations
    infinitesimals: their unknown functions, one per coordinate
    coordinates: the independent variables, then the dependent ones as
        plain symbols (y for y(x)), the arguments of the infinitesimals
    janet_basis: the Janet basis of the determining equations
    dimension: the dimension of the symmetry algebra (oo if infinite)
    assumptions: the expressions assumed nonzero: the initials of the
        equations and the factors the Janet basis divides by
    parameter_conditions: the special parameter values the Janet basis
        excludes (see group_classification for them)
    algebra: the Lie algebra (finite dimension only), from the Janet basis
    symmetry_class(): Schwarz's symmetry class of a second or third order ODE
    generators(): generators of the algebra by an ansatz (#9)
    """

    def __init__(
        self,
        equations: Expr | Iterable[Expr],
        dependent: Variables,
        independent: Variables,
        sort_order: WeightFunction = Mgrevlex,
        **limits: Any,
    ) -> None:
        """The determining equations; everything else on first access.
        limits: timeout, max_order, progress of the Janet basis (#20).

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.coordinates, s.infinitesimals
        ([x, y], [X(y, x), Y(y, x)])
        """
        self.equations = [equations] if isinstance(equations, Basic) else list(equations)
        self.dependent = convert_to_iterable(dependent)
        self.independent = convert_to_iterable(independent)
        self.sort_order = sort_order
        self.limits = limits
        system, functions, coordinates = determining_system(
            self.equations, self.dependent, self.independent
        )
        self.determining_equations: list[Expr] = system
        self.infinitesimals: list[Expr] = functions
        self.coordinates: list[Basic] = coordinates
        self._generators: dict[Any, list[tuple[Expr, ...]]] = {}

    @cached_property
    def janet_basis(self) -> JanetBasis:
        """The Janet basis of the determining equations.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.janet_basis.rank()
        2
        """
        return JanetBasis(
            self.determining_equations,
            self.infinitesimals,
            self.coordinates,
            self.sort_order,
            **self.limits,
        )

    @property
    def dimension(self) -> Any:
        """The dimension of the symmetry algebra, oo if infinite.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.dimension
        2
        """
        return self.janet_basis.rank()

    @property
    def is_finite(self) -> bool:
        """Whether the symmetry algebra is finite-dimensional.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.is_finite
        True
        """
        return bool(self.dimension != oo)

    @cached_property
    def assumptions(self) -> list[Expr]:
        """The expressions assumed nonzero: the initials of the equations and the
        factors the Janet basis divides by.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.assumptions
        [y]
        """
        result = initials(self.equations, self.dependent, self.independent)
        for e in self.janet_basis.assumed_nonzero():
            if e not in result:
                result.append(e)
        return result

    @property
    def parameter_conditions(self) -> list[list[Expr]]:
        """The special parameter values the Janet basis excludes.

        >>> from sympy import Function, symbols
        >>> x, a = symbols("x a")
        >>> y = Function("y")(x)
        >>> LieSymmetries(y.diff(x, 2) + a * y.diff(x) ** 2, y, x).parameter_conditions
        [[a]]
        """
        return self.janet_basis.parameter_conditions()

    @cached_property
    def algebra(self) -> LieAlgebra:
        """ValueError if the algebra is infinite.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.algebra.type().name
        'l2,1'
        """
        return LieAlgebra.from_janet_basis(self.janet_basis)

    def symmetry_class(self) -> str:
        """Schwarz's symmetry class of a second or third order ODE, from the
        Janet basis without solving it (see delierium.symmetry_classes):
        "trivial", "S^2_1", "S^2_{2,1}", ..., "S^3_7".

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x).symmetry_class()
        'S^3_{2,2}'
        >>> LieSymmetries(y.diff(x, 2) - y**2, y, x).symmetry_class()  # Kamke 6.1
        'S^2_{2,2}'
        """
        if len(self.equations) != 1 or len(self.dependent) != 1 or len(self.independent) != 1:
            raise ValueError("symmetry classes are for a single ODE")
        order = ode_order(self.equations[0], self.dependent[0])
        return symmetry_class(order, self.algebra, jets_from_janet_basis(self.janet_basis))

    def generators(
        self,
        max_degree: int = 3,
        functions: Sequence[Expr] | None = None,
        trace: bool | int = False,
        steps: Sequence[Step] | None = None,
    ) -> list[tuple[Expr, ...]]:
        """Generators of the symmetry algebra, each a tuple with one component
        per coordinate, by solve_determining_equations on the Janet basis
        with the steps (default: delierium.solve.default_steps(max_degree,
        functions): integrate the equations of one term, solve linear ODEs,
        an ansatz of monomials of degree <= max_degree in the coordinates and
        functions, by default log, sqrt, exp of them). All of them if as
        many as the dimension are found (complete()); for an infinite
        algebra the ones of this form. trace (1 or True) prints every step,
        2 also their details.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.generators()
        [(1, 0), (-x, y)]
        """
        key = (max_degree, None if functions is None else tuple(functions))
        if key not in self._generators or trace or steps is not None:
            result = solve_determining_equations(
                self.determining_equations,
                self.infinitesimals,
                self.coordinates,
                self.dimension,
                default_steps(max_degree, functions) if steps is None else steps,
                trace,
                reduction_system=[p.expression() for p in self.janet_basis.S],
            )
            if steps is not None:
                return result
            self._generators[key] = result
        return self._generators[key]

    def complete(self, generators: Sequence[Sequence[Any]]) -> bool:
        """Whether generators span the whole (finite) algebra: as many as
        the dimension (they are linearly independent by construction).

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.complete([(1, 0)]), s.complete(s.generators())
        (False, True)
        """
        return self.is_finite and len(generators) == self.dimension

    def verify(self, generators: Sequence[Sequence[Any]]) -> list[VerificationResult]:
        """verify_symmetries for the generators, each a tuple with one
        component per coordinate.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> [bool(r) for r in s.verify([(1, 0), (0, 1)])]
        [True, False]
        """
        return verify_symmetries(self.equations, self.dependent, self.independent, generators)

    def __repr__(self) -> str:
        """The equations and the dimension.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s
        LieSymmetries([y(x)*Derivative(y(x), (x, 2)) + Derivative(y(x), (x, 3))], dimension 2)
        """
        return f"LieSymmetries({self.equations}, dimension {self.dimension})"


def lie_symmetries(
    equations: Expr | Iterable[Expr],
    dependent: Variables,
    independent: Variables,
    sort_order: WeightFunction = Mgrevlex,
) -> LieSymmetries:
    """The Lie point symmetries of a scalar ODE, a system of ODEs or a scalar
    PDE (equations = 0), as a LieSymmetries object: determining equations,
    Janet basis, dimension, assumptions, algebra, and verify() for given
    generators.

    The Blasius equation: two symmetries, the translation and a scaling,
    a non-abelian algebra:

    >>> from sympy import Function, Symbol, diff
    >>> x, y_ = Symbol("x"), Symbol("y")
    >>> y = Function("y")(x)
    >>> blasius = diff(y, x, 3) + y * diff(y, x, 2)
    >>> s = lie_symmetries(blasius, y, x)
    >>> s.dimension, s.coordinates, s.algebra.type().name
    (2, [x, y], 'l2,1')
    >>> [bool(r) for r in s.verify([(1, 0), (x, -y_), (x, y_)])]
    [True, True, False]
    >>> generators = s.generators()
    >>> generators, s.complete(generators)
    ([(1, 0), (-x, y)], True)

    The heat equation has infinitely many:

    >>> t = Symbol("t")
    >>> u = Function("u")(x, t)
    >>> heat = lie_symmetries(diff(u, t) - diff(u, x, 2), u, [x, t])
    >>> heat.dimension, heat.is_finite
    (oo, False)
    """
    return LieSymmetries(equations, dependent, independent, sort_order)
