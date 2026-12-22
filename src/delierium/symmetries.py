"""lie_symmetries: the Lie point symmetries of a differential equation in one
call, from the determining equations to the dimension and structure of the
symmetry algebra (#10). The low-level functions it combines stay available:
overdetermined_system_ode/pde, determining_janet_basis, symmetry_algebra,
verify_symmetries. branch_symmetries splits an ODE of degree > 1 in its
highest derivative into branches (#72).
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from functools import cached_property
from typing import Any

from sympy import Basic, Derivative, Dummy, Expr, Symbol, fraction, ode_order, oo, symbols, together

from delierium.determining import VerificationResult, initials, verify_symmetries
from delierium.differential_thomas import differential_thomas_decomposition
from delierium.infinitesimals import Variables, convert_to_iterable, determining_system
from delierium.janet_basis import JanetBasis
from delierium.lie_algebra import LieAlgebra
from delierium.matrix_order import Mgrevlex, WeightFunction
from delierium.solve import Step, commutators, default_steps, solve_determining_equations
from delierium.symmetry_classes import jets_from_janet_basis, symmetry_class

__all__ = ["Branch", "LieSymmetries", "branch_symmetries", "lie_symmetries"]


class LieSymmetries:  # pylint: disable=too-many-instance-attributes
    """The Lie point symmetries of a scalar ODE, a system of ODEs, a scalar
    PDE or a system of PDEs; see lie_symmetries. Everything is computed on first access.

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
        linearize: bool = False,
    ) -> list[tuple[Expr, ...]]:
        """Generators of the symmetry algebra, each a tuple with one component
        per coordinate, by solve_determining_equations on the Janet basis
        with the steps (default: delierium.solve.default_steps(max_degree,
        functions): integrate the equations of one term, solve linear ODEs,
        an ansatz of monomials of degree <= max_degree in the coordinates and
        functions, by default log, sqrt, exp of them). All of them if as
        many as the dimension are found (complete()); for an infinite
        algebra the ones of this form. trace (1 or True) prints every step,
        2 also their details. For y'' = F with 8 generators of which fewer are
        found, the rest by linearization; linearize: also by the transformation
        to v'' = 0 of the canonical form, which may take minutes (#175).

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x)
        >>> s.generators()
        [(1, 0), (-x, y)]
        """
        key = (max_degree, None if functions is None else tuple(functions), linearize)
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
            if self.is_finite and 0 < len(result) < self.dimension:
                # the algebra is closed: missing generators can be commutators
                result += commutators(result, self.coordinates, self.dimension)
            if (
                0 < len(result) < 8 == self.dimension
                and len(self.equations) == 1
                and len(self.independent) == 1
            ):
                result = self._linearized(result, linearize)
            self._generators[key] = result
        return self._generators[key]

    def _linearized(
        self, generators: list[tuple[Expr, ...]], canonical: bool
    ) -> list[tuple[Expr, ...]]:
        """All 8 generators of a second-order ODE by generators_by_linearization,
        else (canonical) by the transformation to v'' = 0 of its canonical form
        (S^2_8, Theorem 6.14), if they are symmetries; else the generators (#175)."""
        # pylint: disable-next=import-outside-toplevel,cyclic-import
        from delierium.canonical_forms import canonical_form

        # pylint: disable-next=import-outside-toplevel,cyclic-import
        from delierium.linearization import generators_by_linearization, sl3_back

        ode, y, x = self.equations[0], self.dependent[0], self.independent[0]
        found = generators_by_linearization(ode, y, x, generators)
        if found is None:
            if not canonical:
                return generators
            try:
                form = canonical_form(ode, y, self)
            except NotImplementedError:
                return generators
            found = sl3_back(form.sigma, form.rho, x, self.coordinates[1])
        if not all(self.verify(found)):
            return generators
        return [tuple(g) for g in found]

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
    """The Lie point symmetries of a scalar ODE, a system of ODEs, a scalar
    PDE or a system of PDEs (equations = 0), as a LieSymmetries object: determining equations,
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


@dataclass
class Branch:
    """A simple system of the differential Thomas decomposition of a scalar
    ODE (#72, #58): equations (= 0) and inequations (!= 0) in x, y(x) and
    its derivatives, and the parameters; at most one equation in y. kind:

    "ode": one equation of the order of the ODE, the generic branch
    "lower order": one equation of lower order (a singular solution)
    "parameters": a special case of the parameters (see group_classification)
    """

    kind: str
    equations: list[Expr]
    inequations: list[Expr]
    dependent: Expr = field(repr=False)
    independent: Symbol = field(repr=False)

    @cached_property
    def symmetries(self) -> "LieSymmetries | None":
        """The Lie point symmetries of the equation of an "ode" or "lower
        order" branch of order >= 1, None for the other kinds.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> b = branch_symmetries(y.diff(x, 2) ** 2 - y.diff(x) ** 2, y, x)[0]
        >>> b.equations, b.symmetries.dimension
        ([-Derivative(y(x), x) + Derivative(y(x), (x, 2))], 8)
        """
        if self.kind not in ("ode", "lower order"):
            return None
        (equation,) = self.equations
        if ode_order(equation, self.dependent) < 1:
            return None
        return LieSymmetries(equation, self.dependent, self.independent)


def branch_symmetries(ode: Expr, y: Expr, x: Symbol) -> list[Branch]:
    """The branches of a scalar ODE polynomial in x, y and its derivatives
    (= 0; the numerator of a rational one), by the differential Thomas
    decomposition (#72, #58): x is the coefficient field, the parameters
    are split on. A branch has one equation in y, of the order of the ODE
    or lower, and inequations; its prolongations are consequences, so
    branches whose equations contradict each other's derivatives are gone
    (y'**2 = y with y'' = 1/2 only when y' != 0). The generic branches come
    first; each has its own symmetries (Branch.symmetries), while
    lie_symmetries of the whole equation gives those common to all factors
    and assumes the inequations silently. ValueError if the ODE is not
    polynomial.

    (y'' - y)(y'' + y) = 0: the whole equation has two symmetries, those
    common to both factors; each branch has the eight of a linear equation
    (y = 0 belongs to the first, the second excludes it):

    >>> from sympy import Function, Symbol
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> ode = (y.diff(x, 2) - y) * (y.diff(x, 2) + y)
    >>> for b in branch_symmetries(ode, y, x):
    ...     print(b.kind, b.equations, b.inequations, b.symmetries.dimension)
    ode [-y(x) + Derivative(y(x), (x, 2))] [] 8
    ode [y(x) + Derivative(y(x), (x, 2))] [y(x)] 8
    >>> lie_symmetries(ode, y, x).dimension
    2

    Kamke 6.237, a**2 y''**2 - 2 a x y'' + y' = 0: one generic branch, with
    the discriminant y' - x**2 != 0 that lie_symmetries assumes; y' = 0 for
    a = 0; y' = x**2 a solution only for a = 1/2 (y'' = 2 x gives
    x**2 (2 a - 1)**2 = 0):

    >>> a = Symbol("a")
    >>> for b in branch_symmetries(
    ...     a**2 * y.diff(x, 2) ** 2 - 2 * a * x * y.diff(x, 2) + y.diff(x), y, x
    ... ):
    ...     print(b.kind, b.equations[1:], b.inequations)
    ode [] [-x**2 + Derivative(y(x), x), a]
    parameters [a] []
    parameters [2*a - 1] []
    """
    n = ode_order(ode, y)
    jets = list(symbols(f"y0:{n + 1}", cls=Dummy))
    to_jets = {Derivative(y, (x, k)): jets[k] for k in range(n, 0, -1)}
    polynomial = fraction(together(ode.xreplace(to_jets).xreplace({y: jets[0]})))[0]
    if not polynomial.is_polynomial(*polynomial.free_symbols):
        raise ValueError(f"not polynomial: {ode}")
    to_y = {jets[k]: Derivative(y, (x, k)) for k in range(n, 0, -1)} | {jets[0]: y}
    # without the normal form: its Groebner bases may not end (Kamke 6.245)
    branches = [
        Branch(_kind(system.equations, y, n), system.equations, system.inequations, y, x)
        for system in differential_thomas_decomposition(
            [polynomial.xreplace(to_y)], functions=[y], normal_form=False
        )
    ]
    kinds = ["ode", "lower order", "parameters"]
    return sorted(branches, key=lambda b: kinds.index(b.kind))


def _kind(equations: list[Expr], y: Expr, n: int) -> str:
    """The kind of a simple system (see Branch) of an ODE of order n.

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> y = Function("y")(x)
    >>> _kind([y.diff(x, 2) - y], y, 2), _kind([y.diff(x)], y, 2), _kind([y.diff(x, 2), a], y, 2)
    ('ode', 'lower order', 'parameters')
    """
    if any(not e.has(y) for e in equations):
        return "parameters"
    return "ode" if ode_order(equations[0], y) == n else "lower order"
