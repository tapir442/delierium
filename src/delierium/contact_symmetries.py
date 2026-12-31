"""Contact symmetries of a scalar ODE of order n >= 3 (#157; Hydon, Symmetry
Methods for Differential Equations, 7.2; Bluman, Anco, Symmetry and Integration
Methods, 2.7.2 and 3.5).

The infinitesimals of a contact transformation depend on p = y' too, and the
contact condition dy = p dx gives them all from one function, the characteristic
W(x, y, p):

    xi = -W_p,    eta = W - p W_p,    zeta = W_x + p W_y (that of y').

It is a point symmetry if W is linear in p, W = eta - p xi. With the total
derivative D on the solutions of y^(n) = f, the determining equation is

    D^n W = sum_k f_(y^(k)) D^k W,

linear in W and split by y'', ..., y^(n-1). For n = 2 nothing is left to split
by: infinitely many symmetries.
"""

from collections.abc import Sequence
from functools import cached_property
from typing import Any

from sympy import (
    Derivative,
    Expr,
    Function,
    S,
    Symbol,
    default_sort_key,
    diff,
    expand,
    factor_list,
    fraction,
    ode_order,
    oo,
    sqrt,
    sympify,
    together,
)

from delierium.determining import simplified_residue
from delierium.infinitesimals import (
    _solved_form,
    checked_arguments,
    plain_symbol,
    split_jet_coefficients,
)
from delierium.janet_basis import JanetBasis
from delierium.lie_algebra import LieAlgebra, VectorField
from delierium.solve import commutators, default_steps, solve_determining_equations


class ContactSymmetries:
    """The contact symmetries of a scalar ODE of order 3 or higher; see
    contact_symmetries. Everything but the determining equations is computed on
    first access.

    coordinates: x, y and p = y' as symbols, the arguments of W
    characteristic: the unknown function W(x, y, p)
    determining_equations: the linear determining equations of W
    janet_basis, dimension: their Janet basis and its rank
    """

    def __init__(self, equation: Expr, dependent: Expr, independent: Symbol, **limits: Any) -> None:
        """The determining equations. limits: timeout, max_order, progress of the
        Janet basis (#20).

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> ContactSymmetries(y.diff(x, 3), y, x).determining_equations[-1]
        Derivative(W(x, y, p), (p, 3))
        """
        (ode,), (y,), (x,) = checked_arguments(equation, dependent, independent)
        self.equation, self.dependent = ode, y
        self.limits = limits
        self.order = int(ode_order(ode, y))
        if self.order < 3:
            raise ValueError("contact symmetries of an ODE of order 3 or higher only")
        used = {s.name for s in ode.free_symbols} | {plain_symbol(y).name}
        name = next(n for n in ("p", *(f"p{k}" for k in range(1, len(used) + 2))) if n not in used)
        self.coordinates: list[Symbol] = [x, plain_symbol(y), Symbol(name)]
        # y'', y''', ... as derivatives of a function: the jet variables to split by
        v = Function("v")(x)  # pylint: disable=not-callable
        self._jet = [*self.coordinates[1:], *(v.diff(x, k) for k in range(1, self.order))]
        _, value = _solved_form([ode], [y], x)[y]
        self._rhs = self._in_jets(value)
        self.characteristic: Expr = Function("W")(*self.coordinates)  # pylint: disable=not-callable
        self.determining_equations: list[Expr] = split_jet_coefficients(
            self._condition(self.characteristic), [v]
        )
        self._generators: dict[Any, list[Expr]] = {}

    def _in_jets(self, e: Expr) -> Expr:
        """e in x, y, p, v', v'', ... for x, y(x), y', y'', y''', ..."""
        y, x = self.dependent, self.coordinates[0]
        derivatives = {Derivative(y, (x, k)): self._jet[k] for k in range(1, self.order)}
        return e.xreplace({**derivatives, y.diff(x): self._jet[1]}).xreplace({y: self._jet[0]})

    def _total(self, e: Expr) -> Expr:
        """The total derivative D e on the solutions of the ODE."""
        result = e.xreplace(self._as_symbols).diff(self.coordinates[0])
        following = [*self._jet[1 : self.order], self._rhs]
        for q, after in zip(self._jet, following, strict=False):
            slope = e.xreplace(self._as_symbols).diff(self._as_symbols.get(q, q))
            result += slope * after
        return expand(result.xreplace({s: q for q, s in self._as_symbols.items()}))

    @cached_property
    def _as_symbols(self) -> dict[Expr, Symbol]:
        """v', v'', ... as symbols: partial derivatives for fixed jets."""
        return {q: Symbol(f"_v{k}") for k, q in enumerate(self._jet) if k >= 2}

    def _condition(self, W: Expr) -> Expr:
        """D^n W - sum_k f_(y^(k)) D^k W."""
        derivatives = [W]
        for _ in range(self.order):
            derivatives.append(self._total(derivatives[-1]))
        f = self._rhs.xreplace(self._as_symbols)
        back = {s: q for q, s in self._as_symbols.items()}
        result = derivatives[self.order]
        for q, d in zip(self._jet, derivatives[: self.order], strict=False):
            result -= f.diff(self._as_symbols.get(q, q)).xreplace(back) * d
        return expand(result)

    @cached_property
    def janet_basis(self) -> JanetBasis:
        """The Janet basis of the determining equations.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> ContactSymmetries(y.diff(x, 3) - y, y, x).janet_basis.rank()
        5
        """
        return JanetBasis(
            self.determining_equations, [self.characteristic], self.coordinates, **self.limits
        )

    @property
    def dimension(self) -> Any:
        """The dimension of the algebra, at most 10 for order 3.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> ContactSymmetries(y.diff(x, 3), y, x).dimension
        10
        """
        return self.janet_basis.rank()

    def generators(
        self, max_degree: int = 3, functions: Sequence[Expr] | None = None
    ) -> list[Expr]:
        """The characteristics W of generators, by the steps of
        LieSymmetries.generators; complete if as many as the dimension.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> ContactSymmetries(y.diff(x, 3) - y.diff(x, 2) ** 2, y, x).generators()
        [1, p, x, -p*x + y, exp(-p)]
        """
        key = (max_degree, None if functions is None else tuple(functions))
        if key not in self._generators:
            choices = [functions]
            if functions is None and (roots := self._roots()):
                choices.insert(0, roots)
            result: list[Expr] = []
            for choice in choices:
                found = self._solved(max_degree, choice)
                if len(found) > len(result):
                    result = found
                if len(result) == self.dimension:
                    break
            self._generators[key] = result
        return self._generators[key]

    def _roots(self) -> list[Expr]:
        """The square roots of the factors in the denominators of the Janet
        basis, a power of one coordinate aside: sqrt(p**2 + 1) for circles."""
        factors = {
            base
            for q in self.janet_basis.S
            for base, _ in factor_list(fraction(together(q.expression()))[1])[1]
            if base not in self.coordinates and base.has(*self.coordinates)
        }
        return [sqrt(base) for base in sorted(factors, key=default_sort_key)]

    def _solved(self, max_degree: int, functions: Sequence[Expr] | None) -> list[Expr]:
        """The characteristics found with these functions in the ansatz, and
        their commutators: the algebra is closed."""
        found = solve_determining_equations(
            self.determining_equations,
            [self.characteristic],
            self.coordinates,
            self.dimension,
            default_steps(max_degree, functions),
            reduction_system=[q.expression() for q in self.janet_basis.S],
        )
        result = [W for (W,) in found]
        if self.dimension != oo and 0 < len(result) < self.dimension:
            fields = [self.vector_field(W).coefficients for W in result]
            p = self.coordinates[2]
            result += [
                expand(c[1] - p * c[0])
                for c in commutators(fields, self.coordinates, self.dimension)
            ]
        return result

    def vector_field(self, W: Expr) -> VectorField:
        """The vector field xi d/dx + eta d/dy + zeta d/dp of the characteristic W.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = ContactSymmetries(y.diff(x, 3), y, x)
        >>> p = s.coordinates[2]
        >>> s.vector_field(p**2).coefficients  # not a point symmetry
        (-2*p, -p**2, 0)
        """
        x, y, p = self.coordinates
        W = sympify(W)
        slope = diff(W, p)
        components = (-slope, W - p * slope, diff(W, x) + p * diff(W, y))
        return VectorField([expand(c) for c in components], self.coordinates)

    def is_point_symmetry(self, W: Expr) -> bool:
        """Whether the characteristic W belongs to a point symmetry: linear in p.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = ContactSymmetries(y.diff(x, 3), y, x)
        >>> p = s.coordinates[2]
        >>> s.is_point_symmetry(x * p - 1), s.is_point_symmetry(p**2)
        (True, False)
        """
        return bool(simplified_residue(diff(W, self.coordinates[2], 2)) == S.Zero)

    def verify(self, W: Expr) -> bool:
        """Whether W is the characteristic of a contact symmetry.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> s = ContactSymmetries(y.diff(x, 3), y, x)
        >>> p = s.coordinates[2]
        >>> s.verify(p**2), s.verify(p**3)
        (True, False)
        """
        return bool(simplified_residue(self._condition(sympify(W))) == S.Zero)

    def algebra(self) -> LieAlgebra:
        """The Lie algebra of the generators; ValueError if not all are found.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> algebra = ContactSymmetries(y.diff(x, 3), y, x).algebra()
        >>> algebra.is_semisimple()  # sp(4)
        True
        """
        generators = self.generators()
        if len(generators) != self.dimension:
            raise ValueError(f"{len(generators)} of {self.dimension} generators found")
        return LieAlgebra([self.vector_field(W) for W in generators], self.coordinates)

    def __repr__(self) -> str:
        """The equation and the dimension.

        >>> from sympy import Function, Symbol
        >>> x = Symbol("x")
        >>> y = Function("y")(x)
        >>> ContactSymmetries(y.diff(x, 3), y, x)
        ContactSymmetries(Derivative(y(x), (x, 3)), dimension 10)
        """
        return f"ContactSymmetries({self.equation}, dimension {self.dimension})"


def contact_symmetries(
    equation: Expr, dependent: Expr, independent: Symbol, **limits: Any
) -> ContactSymmetries:
    """The contact symmetries of a scalar ODE equation = 0 of order 3 or higher
    (infinitely many for order 2), by their characteristics W(x, y, p), p = y'.

    y''' = 0 has ten (Hydon 7.2), seven of them point symmetries:

    >>> from sympy import Function, Symbol
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> s = contact_symmetries(y.diff(x, 3), y, x)
    >>> s.dimension, len(s.generators())
    (10, 10)
    >>> [W for W in s.generators() if not s.is_point_symmetry(W)]
    [p**2, p*(p*x - 2*y), p**2*x**2/4 - p*x*y + y**2]
    """
    return ContactSymmetries(equation, dependent, independent, **limits)
