"""
Janet Basis
"""

import functools
import time
from collections import OrderedDict, namedtuple
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from itertools import permutations, product
from typing import Any

import sympy as sp
from more_itertools import bucket, flatten
from sympy import Add, Basic, Expr, Mul, Symbol, Tuple, default_sort_key, numer, oo, together
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.exponential import ExpBase
from sympy.polys.polyerrors import CoercionFailed, PolynomialError
from sympy.polys.rings import sring

from delierium.coefficients import (
    ONE,
    Coeff,
    CoeffLike,
    cofactors,
    fresh_field,
    irreducible_factors,
    primitive,
)
from delierium.helpers import (
    Derivative,
    ltf,
    show_output,
)
from delierium.matrix_order import Context, Mgrevlex, Mgrlex, WeightFunction
from delierium.multipliers import (
    MultiplierClass,
    in_janet_class,
    janet_completion,
    vec_multipliers,
)

__all__ = [
    "LHDP",
    "SCHWARZ_TYPES",
    "Dterm",
    "JanetBasis",
    "JanetType",
    "LHDPList",
    "LimitExceededError",
    "Progress",
    "autoreduce",
    "complete",
    "complete_system",
    "integrability_conditions",
    "is_janet_basis_of",
    "janet_type",
    "nonzero_factors",
    "reduce_by_system",
    "split_assumptions",
    "vec_multipliers",
]

# the orders of a derivative by each independent variable
Order = list[int]
# The comparison vector of a term: its derivative as a tuple of ints, the
# orders by each independent variable (Order) followed by a 0/1 marker of its
# function among the dependent ones. For the dependent functions (w, z) and
# the independent variables (x, y), z_xxy is (2, 1, 0, 1) and w is (0, 0, 1, 0).
#
# - Ranking: a weight matrix M (matrix_order.Mlex, Mgrlex, Mgrevlex) ranks a
#   term above another if the first nonzero entry of M (v1 - v2) is positive
#   (Context.gt; Riquier's "cotes", Schwarz, Term orders and Rankings, pp. 43).
# - Identity: equal vectors mean the same derivative, so the vector is the key
#   of a term within an LHDP (dict keys in reductions, hashes), a tuple of ints
#   instead of a SymPy Derivative, cheap to compute, compare and hash.
ComparisonVector = tuple[int, ...]
# JanetBasis._assumptions: (the factors, split_assumptions of them)
_AssumptionCache = tuple[list[Expr], tuple[list[list[Expr]], list[Expr]]]


def function_marker(dependent: Sequence[Basic], func: Basic) -> list[int]:
    """The function part of a comparison vector: 1 at the position of func
    among the dependent functions, 0 elsewhere.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> z, w = Function("z")(x), Function("w")(x)
    >>> function_marker([z, w], w)
    [0, 1]
    """
    iv = [0] * len(dependent)
    if func in dependent:
        iv[dependent.index(func)] = 1
    return iv


def compute_order(
    derivative: Basic, independent: Sequence[Basic], comp_order: Callable[[Basic], Order]
) -> Order:
    """Computes the monomial tuple from the derivative part.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> (
    ...     compute_order(z.diff(x, 2, y), [x, y], ctx.order_of_derivative),
    ...     compute_order(z, [x, y], None),
    ... )
    ([2, 1], [0, 0])
    """
    if derivative.is_Derivative:
        return comp_order(derivative)
    # the unknown itself, e.g. the term w in w + 2 y z_x: order 0
    return [0] * len(independent)


class Dterm:
    """A term coeff * derivative of a linear homogeneous differential
    polynomial (LHDP): the coefficient (a Coeff), the derivative of an
    unknown function, and its order and comparison vector for the ranking
    of the context. Terms are compared by their derivatives only.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> Dterm(x, z.diff(x), ctx) > Dterm(y, z.diff(y), ctx)
    True
    """

    __slots__ = ["coeff", "comparison_vector", "context", "derivative", "function", "order"]
    coeff: Coeff
    comparison_vector: ComparisonVector
    context: Context
    derivative: Expr
    function: Expr
    order: Order

    def __init__(self, coeff: CoeffLike, derivative: Expr, context: Context) -> None:
        """A term coeff * derivative: its function, order and comparison vector.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> t.coeff, t.function, t.order, t.comparison_vector
        (x, z(x, y), [1, 0], (1, 0, 1))
        """
        self.coeff = coeff if isinstance(coeff, Coeff) else Coeff(coeff)
        self.derivative = derivative
        self.context = context
        if self.derivative.is_Derivative:
            self.function = self.derivative.args[0]
        else:
            self.function = self.derivative

        self.order = self._compute_order()
        self.comparison_vector = self._compute_comparison_vector()

    def copy(self) -> "Dterm":
        """Shallow copy; coefficients are changed in place elsewhere, so
        a Dterm must not be shared between differential polynomials.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> c = t.copy()
        >>> c is t, c == t
        (False, True)
        """
        new = object.__new__(Dterm)
        for slot in self.__slots__:
            setattr(new, slot, getattr(self, slot))
        return new

    def expression(self) -> Expr:
        """The term as a SymPy expression.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> t.expression()
        x*Derivative(z(x, y), x)
        """
        return self.coeff.as_expr() * self.derivative

    def _compute_comparison_vector(self) -> ComparisonVector:
        """The comparison vector of the term, see ComparisonVector.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> w, z = Function("w")(x, y), Function("z")(x, y)
        >>> ctx = Context([w, z], [x, y])
        >>> Dterm(coeff=1, derivative=z.diff(x, x, y), context=ctx).comparison_vector
        (2, 1, 0, 1)
        >>> Dterm(coeff=y, derivative=w, context=ctx).comparison_vector
        (0, 0, 1, 0)
        """
        iv = function_marker(self.context.dependent, self.function)
        return tuple(self.order + iv)

    def __str__(self) -> str:
        """The term printed, D for Derivative.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> str(t), str(Dterm(1, z, ctx))
        ('(x) * D(z(x, y), x)', 'z(x, y)')
        """
        result = f"{self.derivative}" if self.coeff == 1 else f"({self.coeff}) * {self.derivative}"
        return result.replace("Derivative", "D")

    def _compute_order(self) -> Order:
        """computes the monomial tuple from the derivative part

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> t._compute_order()
        [1, 0]
        """
        return compute_order(
            self.derivative, self.context.independent, self.context.order_of_derivative
        )

    def __lt__(self, other: "Dterm") -> bool:
        """
        >>> from sympy import *
        >>> from delierium.matrix_order import Mlex
        >>> x, y, z = symbols("x, y, z")
        >>> g = Function("g")(x, y, z)
        >>> h = Function("h")(x, y, z)
        >>> f = Function("f")(x, y, z)
        >>> ctx = Context((f, g, h), (x, y, z), Mlex)
        >>> dterm1 = Dterm(derivative=Derivative(f, x, y), coeff=x**2, context=ctx)
        >>> dterm2 = Dterm(derivative=Derivative(f, x, y, z), coeff=1, context=ctx)
        >>> print(dterm1 < dterm2)
        True
        """
        # terms of the same derivative are not ordered: gt of equal
        # comparison vectors is False, the coefficients need no comparison
        return self.context.gt(other.comparison_vector, self.comparison_vector)

    def __eq__(self, other: object) -> bool:
        """Equal derivative and coefficient.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> t == Dterm(x, z.diff(x), ctx), t == Dterm(2, z.diff(x), ctx)
        (True, False)
        """
        if not isinstance(other, Dterm):
            return NotImplemented
        return self is other or (
            self.comparison_vector == other.comparison_vector and self.coeff == other.coeff
        )

    def show(self, rich: bool = True) -> str | Basic:
        """The term in Lie's notation (rich) or as str.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> t.show(rich=False), t.show()
        ('(x) * D(z(x, y), x)', x*z_x)
        """
        if not rich:
            return str(self)
        return ltf(
            self.expression(), self.context.dependent, self.context.independent, printer=False
        )

    def diff(self, *variables: Basic) -> list["Dterm"]:
        """The derivative by the variables, a list of terms (product rule).
        Key optimization within janet_basis. Avoids long intermediate results

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> [str(d) for d in t.diff(x)]
        ['D(z(x, y), x)', '(x) * D(z(x, y), (x, 2))']
        """
        if len(variables) > 1:
            # the product rule below holds for one variable only; for
            # several, differentiate one after the other (Leibniz rule)
            terms = [self]
            for v in variables:
                terms = [t for term in terms for t in term.diff(v)]
            return terms
        f = self.coeff
        g = self.derivative
        fprime = f.diff(*variables)
        result: list[Dterm] = []
        if fprime:
            result = [Dterm(coeff=fprime, derivative=g, context=self.context)]
        gprime = _derivative_by(g, variables[0])
        d2 = Dterm(coeff=f, derivative=gprime, context=self.context)
        if d2:
            result.append(d2)
        return result

    def __hash__(self) -> int:
        # only the derivative: equal terms have equal comparison vectors, and
        # a coefficient has no cheap hash that agrees with its == (#61:
        # cos**2 + sin**2 - 1 == 0); a tuple of ints, the same in every run
        """The hash of the comparison vector only.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> t = Dterm(x, z.diff(x), ctx)
        >>> hash(t) == hash(Dterm(2, z.diff(x), ctx))
        True
        """
        return hash(self.comparison_vector)


def _derivative_by(g: Expr, v: Basic) -> Expr:
    """dg/dv for g a function of symbols or a derivative of one, built
    directly in SymPy's canonical form: g.diff(v) goes through
    Derivative.doit, more than ten times slower, and was most of the time
    of LHDP.diff.

    >>> from sympy import Function, symbols
    >>> x, y, t = symbols("x y t")
    >>> f = Function("f")(x, y, t)
    >>> all(
    ...     _derivative_by(g, v) == g.diff(v)
    ...     for g in [f, f.diff(x), f.diff(x, 2, y)]
    ...     for v in [x, y, t, symbols("s")]
    ... )
    True
    """
    function = g.expr if isinstance(g, Derivative) else g
    if not (
        isinstance(v, Symbol)
        and v in function.args
        and all(isinstance(a, Symbol) for a in function.args)
    ):
        return g.diff(v)
    counts = dict(g.variable_count) if isinstance(g, Derivative) else {}
    counts[v] = counts.get(v, 0) + 1
    # SymPy's own canonical order of the variables, as in Derivative.doit
    pairs = [Tuple(w, n) for w, n in counts.items()]
    return Derivative(function, *Derivative._sort_variable_count(pairs))  # pylint: disable=protected-access


def _canonical_derivatives(e: Basic) -> Basic:
    """e with the variables of its derivatives in canonical order:
    Derivative(X, x, y) and Derivative(X, y, x) must not differ.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> T = Function("T")(x, t)
    >>> _canonical_derivatives(Derivative(T, x, t)) == Derivative(T, x, t).doit()
    True
    >>> _canonical_derivatives(Derivative(T, x, t))
    Derivative(T(x, t), t, x)
    """
    rule = {}
    for d in e.atoms(Derivative):
        ordered = Derivative._sort_variable_count(d.variable_count)  # pylint: disable=protected-access
        if list(ordered) != list(d.variable_count):
            rule[d] = Derivative(d.expr, *ordered)
    return e.xreplace(rule) if rule else e


class _Factor:
    """A factor assumed nonzero, kept as its coefficient: converting every one
    to an expression (as_expr) took a fifth of the time of JanetBasis, though
    only the factors of the basis and of the dropped equations are needed.
    Equal field elements are equal factors.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _Factor(Coeff(2 * x)) == _Factor(Coeff(x) * 2), _Factor(Coeff(x)).as_expr()
    (True, x)
    """

    __slots__ = ("coeff", "key")

    def __init__(self, coeff: Coeff) -> None:
        self.coeff = coeff
        f = coeff.f
        self.key: Any = (f.numer, f.denom) if f is not None else coeff.canonical().as_expr()

    def __hash__(self) -> int:
        return hash(self.key)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _Factor) and self.key == other.key

    def as_expr(self) -> Expr:
        """The factor as an expression."""
        return self.coeff.as_expr()


# the assumptions of an LHDP: expressions, or factors converted only when needed
Assumed = frozenset[Expr | _Factor]


def _as_exprs(assumed: Iterable[Expr | _Factor]) -> frozenset[Expr]:
    """The assumptions as expressions.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> sorted(_as_exprs({y, _Factor(Coeff(x))}), key=str)
    [x, y]
    """
    return frozenset(a.as_expr() if isinstance(a, _Factor) else a for a in assumed)


class LHDP:
    """Linear Homogeneous Differential Polynomial."""

    # those of the leading term, set by normalize
    order: Order
    function: Expr
    comparison_vector: ComparisonVector

    def __init__(
        self,
        e: Basic | int,
        context: Context,
        dterms: Iterable[Dterm] = (),
        assumptions: Iterable[Expr | _Factor] = frozenset(),
    ) -> None:
        """The linear homogeneous differential polynomial e (or the terms
        dterms), normalized: monic, x assumed nonzero for dividing by it.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p, p.assumptions
        (D(z(x, y), x) + (-1/x) * z(x, y), frozenset({x}))
        """
        self.context = context
        self.terms: list[Dterm] = []
        self.multipliers: list[int] = []
        self.nonmultipliers: list[int] = []
        # the factors assumed nonzero in deriving this equation: those of the
        # equations it comes from and those it was divided or multiplied by;
        # the latter as _Factor, converted to expressions only when needed
        # (assumptions)
        self.assumed: Assumed = frozenset(assumptions)
        if dterms:
            self.terms = [t.copy() for t in dterms]
        else:
            # e is only a placeholder (0) when the terms come as dterms
            if isinstance(e, int):
                raise TypeError(f"LHDP({e}, ...) without dterms: e must be an expression")
            self._init(_expanded_in_unknowns(context, _canonical_derivatives(e)))
        # coefficients are in canonical form (coefficients.Coeff), so a
        # vanishing one is recognized
        self.terms = [t for t in self.terms if t.coeff.canonical()]

        self.terms.sort(reverse=True)
        if context.defer_normalize:
            self._set_leading()
        else:
            self.normalize()

    def _assume(self, factor: Coeff) -> None:
        """Record that this equation was divided or multiplied by factor.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> from delierium.coefficients import Coeff
        >>> p._assume(Coeff(y))
        >>> sorted(p.assumptions, key=str)
        [x, y]
        """
        self.assumed |= {_Factor(factor)}

    @property
    def assumptions(self) -> frozenset[Expr]:
        """The factors assumed nonzero in deriving this equation, as expressions.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> LHDP(x * z.diff(x) - z, Context([z], [x, y])).assumptions
        frozenset({x})
        """
        return _as_exprs(self.assumed)

    def _init(self, e: Basic) -> None:
        """The terms of e, the coefficients of equal derivatives collected.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP.__new__(LHDP)
        >>> p.context = ctx
        >>> p._init(z.diff(x) + 2 * z.diff(x) - z)
        >>> [str(t) for t in p.terms]
        ['(-1) * z(x, y)', '(3) * D(z(x, y), x)']
        """
        if e == 0:
            # an equation that vanishes after simplification (#38): no terms
            self.terms = []
            return
        # the coefficients of equal derivatives are collected
        dterms: dict[Expr, Expr] = {}
        rest: list[Expr] = []  # terms without exactly one unknown
        for term in Add.make_args(e):
            try:
                derivative, coeff = analyze_term(self.context, term)
            except ValueError:
                rest.append(term)
                continue
            dterms[derivative] = dterms.get(derivative, sp.S.Zero) + coeff
        # allowed only if they add up to zero (#38: sigma u**(sigma - 1) -
        # sigma u**sigma/u)
        if rest and sp.simplify(Add(*rest)) != 0:
            analyze_term(self.context, rest[0])  # raises the ValueError
        self.terms = [Dterm(derivative=d, coeff=c, context=self.context) for d, c in dterms.items()]

    def expression(self) -> Expr:
        """The polynomial as a SymPy expression.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p.expression()
        Derivative(z(x, y), x) - z(x, y)/x
        """
        return sum(t.expression() for t in self.terms)

    def leading_derivative(self) -> Expr:
        """The highest derivative.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p.leading_derivative()
        Derivative(z(x, y), x)
        """
        return self.terms[0].derivative

    def leading_function(self) -> Expr:
        """The function of the highest derivative.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p.leading_function()
        z(x, y)
        """
        return self.terms[0].function

    def make_monic(self) -> None:
        """Divide by the leading coefficient.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> ctx.defer_normalize = True
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> ctx.defer_normalize = False
        >>> p.make_monic()
        >>> p, p.assumptions
        (D(z(x, y), x) + (-1/x) * z(x, y), frozenset({x}))
        """
        coeff = self.terms[0].coeff
        self.terms[0].coeff = ONE
        if coeff != ONE:
            self._assume(coeff)
            for t in self.terms[1:]:
                t.coeff = (t.coeff / coeff).canonical()

    def normalize(self) -> None:
        """Monic (or with coprime coefficients in a fraction free context).

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> ctx.defer_normalize = True
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> ctx.defer_normalize = False
        >>> p
        (x) * D(z(x, y), x) + (-1) * z(x, y)
        >>> p.normalize()
        >>> p
        D(z(x, y), x) + (-1/x) * z(x, y)
        """
        if self.terms:
            scaled = (
                primitive([t.coeff for t in self.terms]) if self.context.fraction_free else None
            )
            if scaled is not None:
                # the equation is divided by what makes its coefficients
                # coprime; like the leading coefficient in make_monic, that
                # has to be nonzero
                coeff = self.terms[0].coeff
                if coeff != ONE:
                    self._assume(coeff)
                for term, coeff in zip(self.terms, scaled, strict=True):
                    term.coeff = coeff
            else:
                self.make_monic()
        self._set_leading()

    def _set_leading(self) -> None:
        """order, function and comparison vector of the leading term.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p.terms = p.terms[1:]
        >>> p._set_leading()
        >>> p.order, p.function
        ([0, 0], z(x, y))
        """
        if self.terms:
            self.order = self.terms[0].order
            self.function = self.terms[0].function
            self.comparison_vector = self.terms[0].comparison_vector

    def __bool__(self) -> bool:
        """Whether the polynomial has terms (is nonzero).

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> bool(p), bool(_vanished(ctx, []))
        (True, False)
        """
        return len(self.terms) > 0

    def __lt__(self, other: "LHDP") -> bool:
        """Ranked lower: by the first terms that differ.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> q = LHDP(z.diff(y), ctx)
        >>> q < p, p < q
        (True, False)
        """
        for a, b in zip(self.terms, other.terms, strict=False):
            if a != b:
                return a < b
        return False

    def __eq__(self, other: object) -> bool:
        """The same terms.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p == LHDP(x * z.diff(x) - z, ctx), p == LHDP(z.diff(y), ctx)
        (True, False)
        """
        if not isinstance(other, LHDP):
            return False
        if self is other:
            return True
        if len(self.terms) != len(other.terms):
            return False
        return all(a == b for a, b in zip(self.terms, other.terms, strict=True))

    def show(self, rich: bool = True, short: bool = False) -> str:  # pylint: disable=unused-argument
        """Display the terms in Lie's notation (rich), or return them as str.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p.show(rich=False)
        'D(z(x, y), x) + (-1/x) * z(x, y)'
        >>> p.show()
        [z_x, -z/x]
        ''
        """
        if not rich:
            return str(self)
        res = ""
        show_output([t.show() for t in self.terms])
        if self.multipliers or self.nonmultipliers:
            res += f"[{self.multipliers}], [{self.nonmultipliers}]"
        return res

    def diff(self, *args: Basic) -> "LHDP":
        """The derivative by the variables, a new LHDP with the same assumptions.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p.diff(y)
        D(z(x, y), x, y) + (-1/x) * D(z(x, y), y)
        """
        new_dterms: dict[ComparisonVector, Dterm] = {}
        for dterm in self.terms:
            for new_dterm in dterm.diff(*args):
                if new_dterm.comparison_vector in new_dterms:
                    new_dterms[new_dterm.comparison_vector].coeff += new_dterm.coeff
                else:
                    new_dterms[new_dterm.comparison_vector] = new_dterm
        return self.__class__(
            e=0,
            dterms=[t for t in new_dterms.values() if t.coeff],
            context=self.context,
            assumptions=self.assumed,
        )

    def __str__(self) -> str:
        """The terms, and the multipliers and nonmultipliers if set.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> str(p)
        'D(z(x, y), x) + (-1/x) * z(x, y)'
        """
        m = [self.context.independent[i] for i in self.multipliers]
        n = [self.context.independent[i] for i in self.nonmultipliers]
        result = " + ".join([str(t) for t in self.terms])
        if m or n:
            result += f", {m}, {n}"
        return result

    def __repr__(self) -> str:
        """As str.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> p
        D(z(x, y), x) + (-1/x) * z(x, y)
        """
        return str(self)

    def __hash__(self) -> int:
        # the derivatives of the terms, see Dterm.__hash__; not cached, the
        # coefficients change in place
        """The hash of the derivatives of the terms.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> hash(p) == hash(LHDP(z.diff(x) - z / x, ctx))
        True
        """
        return hash(tuple(t.comparison_vector for t in self.terms))


def analyze_term(context: Context, term: Expr) -> tuple[Expr, Expr]:
    """A term of a linear homogeneous equation split into (derivative,
    coefficient).

    The derivative is the one factor of the term that is an unknown of the
    context (a dependent function) or a derivative of one. The coefficient
    is the product of the other factors: it may contain the independent
    variables, parameters and any other functions, also derivatives of
    functions that are not unknowns.

    >>> from sympy import Function, diff, sin, symbols
    >>> from delierium.matrix_order import Context, Mgrevlex
    >>> x, y, a = symbols("x y a")
    >>> f, g = Function("f")(x, y), Function("g")(x)
    >>> context = Context([f], [x, y], Mgrevlex)
    >>> analyze_term(context, a * sin(x) * diff(g, x) * diff(f, x, y))
    (Derivative(f(x, y), x, y), a*sin(x)*Derivative(g(x), x))
    >>> analyze_term(context, f)
    (f(x, y), 1)

    A term without an unknown, or with more than one, is not linear
    homogeneous:

    >>> analyze_term(context, x * f**2)
    Traceback (most recent call last):
    ...
    ValueError: x*f(x, y)**2 is not linear homogeneous in the unknowns [f(x, y)]
    """
    unknowns: list[Expr] = []
    coeffs: list[Expr] = []
    for factor in Mul.make_args(term):
        function = factor.args[0] if factor.is_Derivative else factor
        (unknowns if context.is_dependent(function) else coeffs).append(factor)
    if len(unknowns) != 1:
        unknowns_of_context = list(context.dependent)
        raise ValueError(f"{term} is not linear homogeneous in the unknowns {unknowns_of_context}")
    return unknowns[0], Mul(*coeffs)


def _expanded_in_unknowns(context: Context, e: Basic) -> Basic:
    """e as a sum of terms coefficient * unknown: only the terms whose
    unknown is not a factor of its own (x*(f + g), (x + 1)*(f_x + f)) are
    expanded. The determining equations come expanded already, and expand()
    on their long coefficients took 13 of 174 s over the catalogue.

    >>> from sympy import Function, symbols
    >>> from delierium.matrix_order import Context, Mgrevlex
    >>> x, a = symbols("x a")
    >>> f = Function("f")(x)
    >>> context = Context([f], [x], Mgrevlex)
    >>> _expanded_in_unknowns(context, (a + x) ** 2 * f.diff(x) + x * (f + f.diff(x)))
    x*f(x) + x*Derivative(f(x), x) + (a + x)**2*Derivative(f(x), x)
    """
    dependent = list(context.dependent)
    terms: list[Basic] = []
    expand = False
    for term in Add.make_args(e):
        with_unknowns = [factor for factor in Mul.make_args(term) if factor.has(*dependent)]
        if len(with_unknowns) > 1 or (
            with_unknowns
            and not context.is_dependent(
                with_unknowns[0].args[0] if with_unknowns[0].is_Derivative else with_unknowns[0]
            )
        ):
            expand = True
            terms.extend(Add.make_args(term.expand()))
        else:
            terms.append(term)
    return Add(*terms) if expand else e


def reorder(  # pylint: disable=unused-argument
    S: Iterable[LHDP], context: Context, ascending: bool = False
) -> list[LHDP]:
    """S sorted, the highest leading derivative first unless ascending.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> p = LHDP(x * z.diff(x) - z, ctx)
    >>> q = LHDP(z.diff(y), ctx)
    >>> reorder([q, p], ctx)
    [D(z(x, y), x) + (-1/x) * z(x, y), D(z(x, y), y)]
    >>> reorder([p, q], ctx, ascending=True)
    [D(z(x, y), y), D(z(x, y), x) + (-1/x) * z(x, y)]
    """
    return sorted(S, reverse=not ascending)


def reduce_by_system(e: LHDP, S: list[LHDP], context: Context) -> LHDP | None:
    """e reduced by S as far as possible: no term of the result is a
    derivative of a leading derivative in S; None if e reduces to zero.
    See _reduce_by_system for the assumptions of a vanishing e.

    After each reduction all of S is tried again: a term may become
    reducible by an element tried before (#54). The intermediate results
    are not normalized (in a fraction free context the gcd of all
    coefficients each time), only the result.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> q = LHDP(z.diff(y), ctx)
    >>> reduce_by_system(LHDP(z.diff(x, y) + z.diff(y), ctx), [q], ctx) is None
    True
    >>> reduce_by_system(LHDP(z.diff(x) + z.diff(y), ctx), [q], ctx)
    D(z(x, y), x)
    """
    reduced = _reduce_by_system(e, S, context)
    return reduced if reduced else None


def _reduce_by_system(e: LHDP, S: list[LHDP], context: Context, skip: int = 0) -> LHDP:
    """reduce_by_system, but an e that reduces to zero gives an empty LHDP
    (falsy) with the assumptions its vanishing depends on. e is known to be
    irreducible by S[:skip] (only until it changes).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> zero = _reduce_by_system(LHDP(z.diff(x, y) + z.diff(y), ctx), [LHDP(z.diff(y), ctx)], ctx)
    >>> bool(zero), zero.assumptions
    (False, frozenset())
    """
    original = e
    deferred, context.defer_normalize = context.defer_normalize, True
    try:
        changed, first = True, skip
        while changed:
            changed = False
            for dp in S[first:]:
                enew = _reduce(e, dp, context)
                if context.limits is not None:
                    context.limits.check()
                if not enew:
                    return enew
                if enew is not e:
                    e, first = enew, 0
                    changed = True
                    break
    finally:
        context.defer_normalize = deferred
    if e is not original and not deferred:
        e.normalize()
    return e


def _reduce_inner(e1: LHDP, e2: LHDP, context: Context) -> LHDP:
    """One reduction step of e1 modulo e2 (Schwarz, Algorithm 2.4).

    Finds the first term of e1 that is a derivative ∂^dif of e2's leading
    derivative and eliminates it: lc * e1 - coeff * ∂^dif(e2), lc being
    e2's leading coefficient (1 unless the context is fraction free).

    Returns:
        * e1 itself (same object) if no term of e1 is reducible by e2,
        * an empty LHDP (with the assumptions) if the reduction yields zero,
        * the reduced LHDP otherwise.

    Schwarz, Example 2.33, p. 48
    >>> from sympy import Function, Symbol, simplify
    >>> x = Symbol("x")
    >>> y = Symbol("y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> e1 = LHDP(Derivative(z, y) - ((x**2) / (y**2)) * Derivative(z, x) - z * (x - y) / y**2, ctx)
    >>> e2 = LHDP(Derivative(z, x) + z / x, ctx)
    >>> _reduce_inner(e1, e2, ctx).expression().simplify()
    Derivative(z(x, y), y) + z(x, y)/y
    >>> e1 = LHDP(Derivative(z, y) - ((x**2) / (y**2)) * Derivative(z, x) - z * (x - y) / y**2, ctx)
    >>> e2 = LHDP(Derivative(z, y) + z / y, ctx)
    >>> _reduce_inner(e1, e2, ctx).expression().simplify()
    Derivative(z(x, y), x) + z(x, y)/x
    """
    # the same function: the same marker in the comparison vectors, much
    # cheaper than comparing the functions
    n = len(e2.order)
    marker = e2.comparison_vector[n:]
    for term in e1.terms:
        if term.comparison_vector[n:] != marker:
            continue
        dif = [a - b for a, b in zip(term.order, e2.order, strict=True)]
        if any(d < 0 for d in dif):
            continue
        return _subtract_derivative(e1, e2, term.coeff, _variables_of(context, dif))
    return e1


def _subtract_derivative(e1: LHDP, e2: LHDP, factor: Coeff, variables: Sequence[Basic]) -> LHDP:
    """lc * e1 - factor * ∂^variables(e2), an empty LHDP if that is zero; lc
    is e2's leading coefficient, 1 unless the context is fraction free. The
    result has the assumptions of e1 and e2, and lc.

    With no variables this is step S2 of Algorithm 2.4, e1 - factor * e2.

    Differentiating e2 w.r.t. H yields Y_H twice, from (-x/H) * Y_H and
    from (-x/H**2) * Y; the two contributions cancel (Schwarz, Example 5.16):

    >>> from sympy import Function, Symbol, diff
    >>> x, H = Symbol("x"), Symbol("H")
    >>> X, Y = Function("X")(H, x), Function("Y")(H, x)
    >>> ctx = Context([X, Y], [x, H])
    >>> e1 = LHDP(diff(Y, H, x) + diff(Y, x) / H, ctx)
    >>> e2 = LHDP(diff(Y, x) - x * diff(Y, H) / H - X / (2 * H * x) - x * Y / H**2, ctx)
    >>> print(_reduce(e1, e2, ctx))
    D(Y(H, x), (H, 2)) + (1/(2*x**2)) * D(X(H, x), H) + (1/H) * D(Y(H, x), H) + (-1/H**2) * Y(H, x)
    """
    e2_terms = [dterm for t in e2.terms for dterm in t.diff(*variables)] if variables else e2.terms
    # copies of e1's terms: `hit.coeff -= product` below creates a new
    # coefficient (they are immutable) but rebinds it on the Dterm, which
    # without the copy would be e1's own, changing e1 behind the caller's back.
    # Differentiating e2 may give several terms with the same derivative
    # (product rule), so they must be added up, not kept side by side
    remaining = OrderedDict((t.comparison_vector, t.copy()) for t in e1.terms)
    lc = e2.terms[0].coeff
    if lc != ONE:
        # lc/g * e1 - factor/g * ..., g their gcd: the coefficients grow less
        # (Painlevé VI)
        lc, factor = cofactors(lc, factor)
    assumptions = e1.assumed | e2.assumed
    if lc != ONE:
        # e1 is multiplied by lc: the result is equivalent where lc != 0
        assumptions |= {_Factor(lc)}
        for t in remaining.values():
            t.coeff *= lc
    _subtract_terms(remaining, e2_terms, factor, e2.context)
    dterms = [t for t in remaining.values() if t.coeff]
    if not dterms:
        return _vanished(e2.context, assumptions)
    return LHDP(e=0, context=e2.context, dterms=dterms, assumptions=assumptions)


def _vanished(context: Context, assumptions: Iterable[Expr | _Factor]) -> LHDP:
    """The zero equation an equation reduced to, with the assumptions its
    vanishing depends on; falsy like every LHDP without terms.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> zero = _vanished(ctx, [x])
    >>> bool(zero), zero.assumptions
    (False, frozenset({x}))
    """
    zero = LHDP.__new__(LHDP)
    zero.context = context
    zero.terms, zero.multipliers, zero.nonmultipliers = [], [], []
    zero.assumed = frozenset(assumptions)
    return zero


def _subtract_terms(
    remaining: dict[ComparisonVector, Dterm],
    dterms: Iterable[Dterm],
    factor: Coeff,
    context: Context,
) -> None:
    """remaining -= factor * dterms, the terms keyed by comparison vector:
    a term is added, its coefficient changed in place, or, if it cancels,
    removed (so no term of remaining is 0 that was not before).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> from delierium.coefficients import Coeff
    >>> remaining = {t.comparison_vector: t for t in LHDP(z.diff(x) + z, ctx).terms}
    >>> _subtract_terms(remaining, LHDP(z.diff(x) - z, ctx).terms, Coeff(1), ctx)
    >>> [str(t) for t in remaining.values()]
    ['(2) * z(x, y)']
    """
    scaled = factor != ONE
    for dterm in dterms:
        subtrahend = dterm.coeff * factor if scaled else dterm.coeff
        key = dterm.comparison_vector
        hit = remaining.get(key)
        if hit is None:
            remaining[key] = Dterm(coeff=-subtrahend, derivative=dterm.derivative, context=context)
        elif hit.coeff == subtrahend:
            del remaining[key]
        else:
            hit.coeff -= subtrahend


def _variables_of(context: Context, dif: Sequence[int]) -> list[Basic]:
    """The independent variables, each repeated as often as dif says
    (an exponent vector): the variables to differentiate by.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _variables_of(ctx, [2, 1])
    [x, x, y]
    """
    variables: list[Basic] = []
    for v, d in zip(context.independent, dif, strict=False):
        if d != 0:
            variables.extend([v] * abs(d))
    return variables


def _reduce(e1: LHDP, e2: LHDP, context: Context) -> LHDP:
    """e1 reduced by e2 as far as possible (no normalization).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _reduce(LHDP(z.diff(x, y) - z, ctx), LHDP(z.diff(y), ctx), ctx)
    z(x, y)
    """
    while True:
        new_e1 = _reduce_inner(e1, e2, context)
        if not new_e1:
            return new_e1
        if e1 is new_e1:
            return e1
        e1 = new_e1


def autoreduce(S: Iterable[LHDP], context: Context) -> list[LHDP]:
    """S autoreduced: no element is reducible by the others (ascending).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> a = LHDP(z.diff(x) - z, ctx)
    >>> b = LHDP(z.diff(x) + z.diff(y) - z, ctx)
    >>> autoreduce([a, b], ctx)
    [D(z(x, y), y), D(z(x, y), x) + (-1) * z(x, y)]
    """
    return _autoreduce(S, context)[0]


def _autoreduce(S: Iterable[LHDP], context: Context) -> tuple[list[LHDP], list[LHDP]]:
    """autoreduce, and the equations it dropped (reduced to zero, or equal
    to one kept), for their assumptions.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> a = LHDP(z.diff(x) - z, ctx)
    >>> b = LHDP(z.diff(x) + z.diff(y) - z, ctx)
    >>> _autoreduce([a, b, LHDP(z.diff(x) - z, ctx)], ctx)
    ([D(z(x, y), y), D(z(x, y), x) + (-1) * z(x, y)], [])
    """
    # the rank order; if a reduction makes the coefficients grow, smallest
    # first. Not with arbitrary functions in the coefficients (f(y), g(x)):
    # smallest first, those grow even more (#139)
    S = list(S)
    if context.arbitrary_functions:
        return _autoreduce_rank_order(S, context)
    try:
        return _autoreduce_rank_order(S, context, check=True)
    except _GrowthError:
        return _autoreduce_smallest_first(S, context)


def _check_growth(e: LHDP, reduced: LHDP) -> None:
    """_GrowthError if reducing e gave many more coefficient terms (#139).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _check_growth(LHDP(z.diff(x), ctx), LHDP(z.diff(y), ctx))
    """
    if not reduced or reduced is e:
        return
    size = _size(reduced)
    if size > GROWTH_TERMS and size > GROWTH * _size(e):
        raise _GrowthError


# a reduction in the rank order that gives more coefficient terms than this,
# and GROWTH times those of the equation reduced, makes _autoreduce start
# again smallest first (#139)
GROWTH_TERMS, GROWTH = 20000, 4


class _GrowthError(Exception):
    """A reduction made the coefficients grow too much (#139)."""


def _autoreduce_rank_order(
    S: list[LHDP], context: Context, check: bool = False
) -> tuple[list[LHDP], list[LHDP]]:
    """_autoreduce in the rank order; with check, _GrowthError if a
    reduction makes the coefficients grow too much.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _autoreduce_rank_order(
    ...     [LHDP(z.diff(x) - z, ctx), LHDP(z.diff(x) + z.diff(y) - z, ctx)], ctx
    ... )
    ([D(z(x, y), y), D(z(x, y), x) + (-1) * z(x, y)], [])
    """
    equations, dropped = list(S), []
    i, reduced_by = 0, list[LHDP]()
    while i + 1 < len(equations):
        # after an unchanged pass the rest is irreducible by the head it had:
        # if that is still equations[:i], only equations[i] can reduce it first
        head = equations[: i + 1]
        known = len(reduced_by) == i and all(a is b for a, b in zip(head, reduced_by, strict=False))
        equations, changed, dropped_now = _autoreduce_pass(
            head, equations[i + 1 :], context, skip=i if known else 0, check=check
        )
        dropped += dropped_now
        reduced_by = [] if changed else head
        i = 0 if changed else i + 1
    return equations, dropped


def _autoreduce_smallest_first(
    S: Iterable[LHDP], context: Context
) -> tuple[list[LHDP], list[LHDP]]:
    """_autoreduce, the smallest equation (by the size of its coefficients)
    reduced first: in the rank order, a large equation may be combined with
    another large one although a small one would reduce it (#139).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> a = LHDP(z.diff(x) - z, ctx)
    >>> b = LHDP(z.diff(x) + z.diff(y) - z, ctx)
    >>> _autoreduce_smallest_first([a, b, LHDP(z.diff(x) - z, ctx)], ctx)[0]
    [D(z(x, y), y), D(z(x, y), x) + (-1) * z(x, y)]
    """
    equations = reorder(S, context, ascending=True)
    dropped: list[LHDP] = []
    sizes = {id(e): _size(e) for e in equations}
    changed = True
    while changed:
        changed = False
        for e in sorted(equations, key=lambda e: sizes[id(e)]):
            others = [g for g in equations if g is not e]
            reduced = _reduce_by_system(e, others, context)
            if reduced is e:
                continue
            equations = others
            if not reduced or reduced in equations:
                dropped.append(reduced)
            else:
                sizes[id(reduced)] = _size(reduced)
                equations = reorder([*equations, reduced], context, ascending=True)
            changed = True
            break
    return equations, dropped


def _size(e: LHDP) -> int:
    """The size of e's coefficients: the terms of their numerators and
    denominators (an expression counts as one).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _size(LHDP(z.diff(x) + (x + y) * z, ctx))
    5
    """
    return sum(
        len(t.coeff.f.numer) + len(t.coeff.f.denom) if t.coeff.f is not None else 1 for t in e.terms
    )


def _autoreduce_pass(
    head: list[LHDP], rest: list[LHDP], context: Context, skip: int = 0, check: bool = False
) -> tuple[list[LHDP], bool, list[LHDP]]:
    """One pass of autoreduce: rest reduced by head; (the equations
    ascending, whether one was reduced, the ones dropped). rest is known to
    be irreducible by head[:skip].

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _autoreduce_pass([LHDP(z.diff(x) - z, ctx)], [LHDP(z.diff(x) + z.diff(y) - z, ctx)], ctx)
    ([D(z(x, y), y), D(z(x, y), x) + (-1) * z(x, y)], True, [])
    """
    new: list[LHDP] = []
    dropped: list[LHDP] = []
    changed = False
    for e in rest:
        reduced = _reduce_by_system(e, head, context, skip)
        if check:
            _check_growth(e, reduced)
        changed = changed or e != reduced
        (new if reduced else dropped).append(reduced)
    # a set: e in head on the list took 15 million __eq__ calls over the catalogue
    in_head = set(head)
    dropped += [e for e in new if e in in_head]
    return (
        reorder(head + [e for e in new if e not in in_head], context, ascending=True),
        changed,
        dropped,
    )


def complete(S: Iterable[LHDP], context: Context) -> list[LHDP]:
    """Janet-complete S, polynomials with the same leading function.

    Schwarz, Algorithm C1, p. 385: for every element and each of its
    nonmultipliers, the derivative by that variable is added unless its
    leading monomial already lies in the Janet class of some element.
    Repeat until nothing is missing. The result is not sorted.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> sorted(map(str, complete([LHDP(z.diff(x, 2), ctx), LHDP(z.diff(y), ctx)], ctx)))
    ['D(z(x, y), (x, 2))', 'D(z(x, y), x, y)', 'D(z(x, y), y)']
    """
    result = set(S)
    variables = range(len(context.independent))
    while True:
        orders = [dp.order for dp in result]
        classes = [(dp, *vec_multipliers(dp.order, orders, variables)) for dp in result]
        missing = []
        added = set()  # two elements may give the same derivative in one pass (#54)
        for dp, _, nonmultipliers in classes:
            for n in nonmultipliers:
                raised = list(dp.order)
                raised[n] += 1
                if tuple(raised) not in added and not any(
                    in_janet_class(raised, other.order, mult, nonmult)
                    for other, mult, nonmult in classes
                ):
                    added.add(tuple(raised))
                    missing.append(dp.diff(context.independent[n]))
        if not missing:
            return list(result)
        result.update(missing)


def minimize(S: list[LHDP], context: Context) -> tuple[list[LHDP], list[LHDP]]:
    """The minimal reduced Janet basis from a Janet basis S (#54).

    For each leading function: the leading derivatives of the minimal Janet
    basis are the Janet completion of the minimal generators of S's leading
    derivatives; one element of S for each is kept. Every element dropped
    reduces to zero by the kept ones, so they generate the same system, and
    their leading derivatives generate the same monomials: they are a Janet
    basis. Then every tail is reduced by the basis (not in a fraction free
    context, where reductions multiply by leading coefficients). If S lacks
    one of the leading derivatives, S is returned unchanged.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
    >>> minimize(janet.S, janet.context)
    ([D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)], [])
    """
    n = len(context.independent)
    kept: list[LHDP] = []
    for function in {e.leading_function() for e in S}:
        by_order: dict[tuple[int, ...], LHDP] = {}
        for e in S:
            if e.leading_function() == function:
                by_order.setdefault(tuple(e.order), e)
        orders = list(by_order)
        generators = [
            m
            for m in orders
            if not any(o != m and all(a >= b for a, b in zip(m, o, strict=True)) for o in orders)
        ]
        wanted = janet_completion(generators, n)
        if not wanted <= set(orders):
            return S, []
        kept += [by_order[m] for m in wanted]
    dropped = []
    for e in S:
        if e not in kept:
            dropped.append(reduced := _reduce_by_system(e, kept, context))
            if reduced:
                # not a minimal basis after all: S stays, and does not depend
                # on these trial reductions
                return S, []
    if context.fraction_free:
        return reorder(kept, context, ascending=True), dropped
    reduced_tails = [_reduce_tail(e, kept, context) for e in kept]
    return reorder(reduced_tails, context, ascending=True), dropped


def _reduce_tail(e: LHDP, basis: list[LHDP], context: Context) -> LHDP:
    """e with every term but the leading one reduced by the basis (monic).

    The terms are lower than e's leading derivative, so e itself never
    reduces them and the leading term stays; e is not rescaled.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _reduce_tail(LHDP(z.diff(x, 2) + z.diff(y), ctx), [LHDP(z.diff(y), ctx)], ctx)
    D(z(x, y), (x, 2))
    """
    while True:
        for term in e.terms[1:]:
            g = next(
                (
                    g
                    for g in basis
                    if g.function == term.function
                    and all(a >= b for a, b in zip(term.order, g.order, strict=True))
                ),
                None,
            )
            if g is not None:
                break
        else:
            return e
        dif = [a - b for a, b in zip(term.order, g.order, strict=True)]
        reduced = _subtract_derivative(e, g, term.coeff, _variables_of(context, dif))
        assert reduced  # the leading term stays
        e = reduced


def complete_system(S: Iterable[LHDP], context: Context) -> list[LHDP]:
    """
    Algorithm C1, p. 385

    >>> from sympy import *
    >>> from delierium.matrix_order import Mgrlex, Mlex

    >>> x, y, z = symbols("x, y, z")
    >>> tvars = (x, y, z)
    >>> w = Function("w")(*tvars)
    >>> # these DPs are constructed from C1, pp 384
    >>> h1 = Derivative(w, x, x, x, y, y, z, z)
    >>> h2 = diff(w, x, x, x, z, z, z)
    >>> h3 = diff(w, x, y, z, z, z)
    >>> h4 = diff(w, x, y)
    >>> ctx = Context((w,), (x, y, z), Mgrlex)
    >>> dps = [LHDP(_, ctx) for _ in [h1, h2, h3, h4]]
    >>> cs = complete_system(dps, ctx)
    >>> # things are sorted up
    >>> for _ in cs:
    ...     print(_)
    D(w(x, y, z), x, y)
    D(w(x, y, z), x, y, z)
    D(w(x, y, z), (x, 2), y)
    D(w(x, y, z), x, y, (z, 2))
    D(w(x, y, z), (x, 2), y, z)
    D(w(x, y, z), (x, 3), y)
    D(w(x, y, z), x, y, (z, 3))
    D(w(x, y, z), (x, 2), y, (z, 2))
    D(w(x, y, z), (x, 3), y, z)
    D(w(x, y, z), (x, 3), (y, 2))
    D(w(x, y, z), (x, 2), y, (z, 3))
    D(w(x, y, z), (x, 3), (z, 3))
    D(w(x, y, z), (x, 3), y, (z, 2))
    D(w(x, y, z), (x, 3), (y, 2), z)
    D(w(x, y, z), (x, 3), y, (z, 3))
    D(w(x, y, z), (x, 3), (y, 2), (z, 2))
    >>> # example from Schwarz, pp 54
    >>> w = Function("w")(x, y)
    >>> z = Function("z")(x, y)
    >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
    >>> g5 = (
    ...     diff(z, x, x, x)
    ...     + diff(w, y, y) * 8 * y**2
    ...     + diff(w, x, x) / y
    ...     - diff(z, x, y) * 4 * y**2
    ...     - diff(z, x) * 32 * y
    ...     - 16 * w
    ... )
    >>> g6 = diff(z, x, x, y) - diff(z, y, y) * 4 * y**2 - diff(z, y) * 8 * y
    >>> ctx = Context((w, z), (x, y), Mgrlex)
    >>> dps = [LHDP(_, ctx) for _ in [g1, g5, g6]]
    >>> cs = complete_system(dps, ctx)
    >>> for _ in cs:  # doctest: +NORMALIZE_WHITESPACE
    ...     print(_)
    D(z(x, y), (y, 2)) + (1/(2*y)) * D(z(x, y), y)
    D(z(x, y), x, (y, 2)) + (1/(2*y)) * D(z(x, y), x, y)
    D(z(x, y), (x, 2), y) + (-4*y**2) * D(z(x, y), (y, 2)) + (-8*y) * D(z(x, y), y)
    D(z(x, y), (x, 3)) + (1/y) * D(w(x, y), (x, 2)) + (8*y**2) * D(w(x, y), (y, 2)) + (-4*y**2) *
    D(z(x, y), x, y) + (-32*y) * D(z(x, y), x) + (-16) * w(x, y)
    """
    s = bucket(S, key=lambda d: d.leading_function())
    res = flatten([complete(s[k], context) for k in s])
    return reorder(res, context, ascending=True)


@dataclass(frozen=True)
class Progress:
    """How far a JanetBasis computation got (#20): the completion passes
    done, the seconds elapsed, the reductions made, and the number of
    equations and the highest order of a leading derivative after the last
    pass.

    >>> Progress(passes=2, elapsed=0.5, reductions=10, size=4, order=3)
    Progress(passes=2, elapsed=0.5, reductions=10, size=4, order=3)
    """

    passes: int
    elapsed: float
    reductions: int
    size: int
    order: int


class LimitExceededError(Exception):
    """A JanetBasis computation stopped by its timeout or max_order: limit
    names the limit, progress (Progress) tells how far it got.

    >>> error = LimitExceededError("timeout", Progress(1, 2.0, 30, 5, 2))
    >>> error.limit, error.progress.passes
    ('timeout', 1)
    >>> print(error)
    timeout exceeded after 1 passes, 2.0 s, 30 reductions: 5 equations, order 2
    """

    def __init__(self, limit: str, progress: Progress) -> None:
        p = progress
        super().__init__(
            f"{limit} exceeded after {p.passes} passes, {p.elapsed:.1f} s, "
            f"{p.reductions} reductions: {p.size} equations, order {p.order}"
        )
        self.limit = limit
        self.progress = progress


class _Limits:
    """The limits of one JanetBasis computation, set as context.limits:
    check() after every reduction (the timeout), observe() after every
    completion pass (max_order, the progress callback). A single reduction
    is not interrupted, so a timeout can be overrun by one reduction.

    >>> limits = _Limits(timeout=None, max_order=1, progress=print)
    >>> limits.check()
    >>> limits.reductions
    1
    """

    def __init__(
        self,
        timeout: float | None,
        max_order: int | None,
        progress: Callable[[Progress], None] | None,
    ) -> None:
        self.timeout, self.max_order, self.callback = timeout, max_order, progress
        self.start = time.perf_counter()
        self.passes = self.reductions = self.size = self.order = 0

    def progress(self) -> Progress:
        """The progress so far.

        >>> _Limits(None, None, None).progress().passes
        0
        """
        return Progress(
            self.passes, time.perf_counter() - self.start, self.reductions, self.size, self.order
        )

    def check(self) -> None:
        """Count a reduction; LimitExceededError if the timeout has passed.

        >>> limits = _Limits(timeout=0.0, max_order=None, progress=None)
        >>> limits.check()
        Traceback (most recent call last):
        ...
        delierium.janet_basis.LimitExceededError: timeout exceeded after 0 passes, ...
        """
        self.reductions += 1
        if self.timeout is not None and time.perf_counter() - self.start > self.timeout:
            raise LimitExceededError("timeout", self.progress())

    def observe(self, S: Sequence[LHDP], passes: int | None = None) -> None:
        """Record the system after a completion pass (passes=0: the input),
        report it to the callback; LimitExceededError if a leading derivative is
        of higher order than max_order.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> limits = _Limits(timeout=None, max_order=1, progress=None)
        >>> limits.observe([LHDP(z.diff(x, y), ctx)])
        Traceback (most recent call last):
        ...
        delierium.janet_basis.LimitExceededError: max_order exceeded after 1 passes, ...
        """
        self.passes = self.passes + 1 if passes is None else passes
        self.size = len(S)
        self.order = max((sum(e.order) for e in S), default=0)
        if self.callback is not None and passes is None:
            self.callback(self.progress())
        if self.max_order is not None and self.order > self.max_order:
            raise LimitExceededError("max_order", self.progress())
        if self.timeout is not None and time.perf_counter() - self.start > self.timeout:
            raise LimitExceededError("timeout", self.progress())


@dataclass(frozen=True)
class _Completion:
    """A state of the completion loop: the system, the equations dropped
    so far (their assumptions count, #31), and whether it is complete."""

    S: tuple[LHDP, ...]
    dropped: tuple[LHDP, ...] = ()
    done: bool = False


def _completion(S: Iterable[LHDP], context: Context) -> tuple[list[LHDP], list[LHDP]]:
    """_completion_step until no integrability condition is new, or S does
    not change: the completed system (ascending) and the equations dropped.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _completion([LHDP(z.diff(x) - x * z, ctx), LHDP(z.diff(y), ctx)], ctx)
    ([D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)], [])
    """
    state = _Completion(tuple(S))
    if context.limits is not None:
        context.limits.observe(state.S, passes=0)
    while True:
        step = _completion_step(state, context)
        if context.limits is not None:
            context.limits.observe(step.S)
        if step.done or step.S == state.S:
            break
        state = step
    return reorder(step.S, context, ascending=True), list(step.dropped)


def _completion_step(state: _Completion, context: Context) -> _Completion:
    """One pass: autoreduce, complete, and add the reduced integrability
    conditions; done if none of them is left.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> step = _completion_step(_Completion((LHDP(z.diff(x) + z.diff(y), ctx),)), ctx)
    >>> step.S, step.done
    ((D(z(x, y), x) + D(z(x, y), y),), True)
    """
    S, dropped = _autoreduce(state.S, context)
    S = complete_system(S, context)
    conditions = list(integrability_conditions_by_function(S, context))
    reductions = [_reduce_by_system(c, S, context) for c in conditions if c]
    dropped += [c for c in conditions if not c]
    dropped += [r for r in reductions if not r or r in S]
    reduced = [r for r in reductions if r]
    if reduced:
        S = reorder(S + [r for r in reduced if r not in S], context, ascending=True)
    return _Completion(tuple(S), state.dropped + tuple(dropped), done=not reduced)


def integrability_conditions_by_function(S: Iterable[LHDP], context: Context) -> Iterator[LHDP]:
    """The integrability conditions of S, computed separately for the
    elements of each leading function.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> S = [LHDP(z.diff(x) - z, ctx), LHDP(z.diff(y) - x * z, ctx)]
    >>> list(integrability_conditions_by_function(S, ctx))
    [D(z(x, y), x) + (-1/x) * D(z(x, y), y) + (1/x) * z(x, y)]
    """
    s = bucket(S, key=lambda d: d.leading_function())
    return flatten(_integrability_conditions_of_function(s[k], context) for k in s)


def _integrability_pairs(
    S: Iterable[LHDP], context: Context
) -> Iterator[tuple[LHDP, Basic, LHDP, list[Basic]]]:
    """(ei, n, ej, m): the derivative of ei by its nonmultiplier n and the
    derivative of ej by the variables m (ej's multipliers only) have the
    same leading derivative.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> S = [LHDP(z.diff(x) - z, ctx), LHDP(z.diff(y) - x * z, ctx)]
    >>> [(n, m) for _, n, _, m in _integrability_pairs(S, ctx)]
    [(x, [y])]
    """
    result = list(S)
    if len(result) == 1:
        return

    indices = list(range(len(context.independent)))

    # reverse order as in context the highest independent is first,
    # but for multiplier computation it is last
    monomials = [(dp, list(dp.order)) for dp in result]

    ms = tuple(monom for _, monom in monomials)

    # multiplier-collection is our M
    multiplier_collection = []
    for dp, monom in monomials:
        # S1
        multipliers, nonmultipliers = vec_multipliers(monom, ms, indices)
        multiplier_collection.append(
            MultiplierClass(
                monom,
                dp,
                [context.independent[i] for i in multipliers],
                [context.independent[i] for i in nonmultipliers],
            )
        )

    for ei, ej in permutations(multiplier_collection, 2):
        for n in ei.nonmultipliers:
            m = _multiplicative_derivative(ei, n, ej, context)
            if m is not None:
                yield ei.dp, n, ej.dp, m


def _integrability_conditions_of_function(S: Iterable[LHDP], context: Context) -> list[LHDP]:
    """The integrability conditions of S, elements of one leading function:
    the differences of the pairs of _integrability_pairs.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> S = [LHDP(z.diff(x) - z, ctx), LHDP(z.diff(y) - x * z, ctx)]
    >>> _integrability_conditions_of_function(S, ctx)
    [D(z(x, y), x) + (-1/x) * D(z(x, y), y) + (1/x) * z(x, y)]
    """
    result = []
    for ei, n, ej, m in _integrability_pairs(S, context):
        result.append(_difference(ei.diff(n), ej.diff(*m) if m else ej, context))
    return result


def _multiplicative_derivative(ei: Any, n: Basic, ej: Any, context: Context) -> list[Basic] | None:
    """The variables (with repetitions) by which ej's leading derivative has to
    be differentiated to become the derivative of ei's leading derivative by
    its nonmultiplier n, using only ej's multipliers, each of them any number
    of times; None if that is impossible.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> S = [LHDP(z.diff(x) - z, ctx), LHDP(z.diff(y) - x * z, ctx)]
    >>> ei = MultiplierClass([1, 0], S[0], [x], [y])
    >>> ej = MultiplierClass([0, 1], S[1], [x, y], [])
    >>> _multiplicative_derivative(ei, y, ej, ctx)
    [x]
    """
    raised = list(ei.monom)
    raised[context.independent.index(n)] += 1
    difference = [a - b for a, b in zip(raised, ej.monom, strict=True)]
    if any(d < 0 for d in difference) or any(
        d and v not in ej.multipliers for v, d in zip(context.independent, difference, strict=True)
    ):
        return None
    return [v for v, d in zip(context.independent, difference, strict=True) for _ in range(d)]


def _difference(d1: LHDP, d2: LHDP, context: Context) -> LHDP:
    """lc2 * d1 - lc1 * d2 as an LHDP, lc1 and lc2 their leading coefficients
    (1 unless the context is fraction free), so that the leading derivatives
    cancel; an empty LHDP if it vanishes, with the assumptions of d1 and d2
    (and lc1, lc2). d1's terms are modified.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _difference(LHDP(z.diff(x, y) - z.diff(y), ctx), LHDP(z.diff(x, y) - x * z, ctx), ctx)
    D(z(x, y), y) + (-x) * z(x, y)
    """
    lc1, lc2 = d1.terms[0].coeff, d2.terms[0].coeff
    assumptions = d1.assumed | d2.assumed
    if lc1 != lc2:
        assumptions |= {_Factor(lc) for lc in (lc1, lc2) if lc != ONE}
        for t in d1.terms:
            t.coeff *= lc2
    else:
        lc1 = ONE
    remaining = {t.comparison_vector: t for t in d1.terms}
    _subtract_terms(remaining, d2.terms, lc1, context)
    dterms = [t for t in remaining.values() if t.coeff]
    if not dterms:
        return _vanished(context, assumptions)
    return LHDP(e=0, context=context, dterms=dterms, assumptions=assumptions)


class JanetBasis:
    """The Janet basis of a system of linear homogeneous PDEs (Schwarz,
    Algorithm JanetBasis): an autoreduced, complete system equivalent to the
    input, built on construction. S holds its elements (LHDP), lowest first.
    From it: the dimension of the solution space (type, rank), the parametric
    and principal derivatives, the factors assumed nonzero
    (assumed_nonzero, parameter_conditions, singular_loci), and the
    representation of an equation by the basis elements.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> basis = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
    >>> basis.S, basis.rank()
    ([D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)], 1)
    """

    def __init__(
        self,
        S: Basic | Iterable[Basic],
        dependent: Iterable[Basic],
        independent: Iterable[Basic],
        sort_order: WeightFunction = Mgrevlex,
        fraction_free: bool = True,
        *,
        timeout: float | None = None,
        max_order: int | None = None,
        progress: Callable[[Progress], None] | None = None,
    ) -> None:
        """
        Parameters:
            * List of homogeneous PDE's
            * List of dependent variables, i.e. the functions to searched for
            * List of variables
            * sort order, default is grevlex
            * fraction_free: during the completion, keep the coefficients of
              every equation coprime polynomials instead of dividing by the
              leading coefficient; this avoids the growth of the rational
              function coefficients. The basis is made monic at the end.
            * timeout (seconds), max_order (of a leading derivative): stop
              with LimitExceededError, which carries the Progress, if exceeded
              (#20); the timeout is checked after every reduction
            * progress: called with the Progress after every completion pass

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> basis = JanetBasis([z.diff(x) - y * z, z.diff(y) - x * z], [z], [x, y], progress=print)
        Progress(passes=1, elapsed=..., reductions=..., size=2, order=1)
        >>> basis.rank()
        1
        >>> JanetBasis([z.diff(x) - y * z, z.diff(y) - x**2 * z], [z], [x, y], max_order=0)
        Traceback (most recent call last):
        ...
        delierium.janet_basis.LimitExceededError: max_order exceeded after 0 passes, ...

        >>> from sympy import *
        >>> from delierium.matrix_order import Mgrlex, Mlex
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> f1 = diff(w, y) + x * diff(z, y) / (2 * y * (x**2 + y)) - w / y
        >>> f2 = diff(z, x, y) + y * diff(w, y) / x + 2 * y * diff(z, x) / x
        >>> f3 = diff(w, x, y) - 2 * x * diff(z, x, 2) / y - x * diff(w, x) / y**2
        >>> f4 = (
        ...     diff(w, x, y)
        ...     + diff(z, x, y)
        ...     + diff(w, y) / (2 * y)
        ...     - diff(w, x) / y
        ...     + x * diff(z, y) / y
        ...     - w / (2 * y**2)
        ... )
        >>> f5 = diff(w, y, y) + diff(z, x, y) - diff(w, y) / y + w / (y**2)
        >>> system_2_24 = [f1, f2, f3, f4, f5]
        >>> checkS = JanetBasis(system_2_24, (w, z), (x, y))
        >>> for _ in checkS.S:
        ...     print(_)
        D(z(x, y), y)
        D(z(x, y), x) + (1/(2*y)) * w(x, y)
        D(w(x, y), y) + (-1/y) * w(x, y)
        D(w(x, y), x)
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
        >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * (y**2) * diff(z, x) - 8 * w * y
        >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * (y**2) * diff(z, y)
        >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
        >>> system_2_25 = [g2, g3, g4, g1]
        >>> checkS = JanetBasis(system_2_25, (w, z), (x, y))
        >>> for _ in checkS.S:
        ...     print(_)
        D(z(x, y), y)
        D(z(x, y), x) + (1/(2*y)) * w(x, y)
        D(w(x, y), y) + (-1/y) * w(x, y)
        D(w(x, y), x)
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> f1 = diff(w, y) + x * diff(z, y) / (2 * y * (x**2 + y)) - w / y
        >>> f2 = diff(z, x, y) + y * diff(w, y) / x + 2 * y * diff(z, x) / x
        >>> f3 = diff(w, x, y) - 2 * x * diff(z, x, 2) / y - x * diff(w, x) / y**2
        >>> f4 = (
        ...     diff(w, x, y)
        ...     + diff(z, x, y)
        ...     + diff(w, y) / (2 * y)
        ...     - diff(w, x) / y
        ...     + x * diff(z, y) / y
        ...     - w / (2 * y**2)
        ... )
        >>> f5 = diff(w, y, y) + diff(z, x, y) - diff(w, y) / y + w / (y**2)
        >>> system_2_24 = [f1, f2, f3, f4, f5]
        >>> checkS = JanetBasis(system_2_24, (w, z), (x, y), Mgrlex)
        >>> for _ in checkS.S:
        ...     print(_)
        D(z(x, y), y)
        D(z(x, y), x) + (1/(2*y)) * w(x, y)
        D(w(x, y), y) + (-1/y) * w(x, y)
        D(w(x, y), x)
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
        >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * (y**2) * diff(z, x) - 8 * w * y
        >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * (y**2) * diff(z, y)
        >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
        >>> system_2_25 = [g2, g3, g4, g1]
        >>> checkS = JanetBasis(system_2_25, (w, z), (x, y), Mgrlex)
        >>> for _ in checkS.S:
        ...     print(_)
        D(z(x, y), y)
        D(z(x, y), x) + (1/(2*y)) * w(x, y)
        D(w(x, y), y) + (-1/y) * w(x, y)
        D(w(x, y), x)
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
        >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * (y**2) * diff(z, x) - 8 * w * y
        >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * (y**2) * diff(z, y)
        >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
        >>> system_2_25 = [g2, g3, g4, g1]
        >>> checkS = JanetBasis(system_2_25, (w, z), (x, y), Mlex)
        >>> for _ in checkS.S:
        ...     print(_)
        D(z(x, y), y)
        D(z(x, y), x, y)
        D(z(x, y), (x, 2))
        w(x, y) + (2*y) * D(z(x, y), x)
        """
        self.S: list[LHDP] = []
        self._assumed: _AssumptionCache | None = None  # cache of assumed_nonzero
        # the equations dropped while computing the basis (reduced to zero, or
        # equal to one kept): their assumptions count as well (#31)
        self._dropped: list[LHDP] = []
        limits = None
        if timeout is not None or max_order is not None or progress is not None:
            limits = _Limits(timeout, max_order, progress)
        with fresh_field():  # a field of its own, see coefficients.fresh_field
            self._build(S, dependent, independent, sort_order, fraction_free, limits)

    def _build(
        self,
        S: Basic | Iterable[Basic],
        dependent: Iterable[Basic],
        independent: Iterable[Basic],
        sort_order: WeightFunction,
        fraction_free: bool,
        limits: "_Limits | None" = None,
    ) -> None:
        """The Janet basis of S: the elements made, completed and minimized,
        within the limits (only while it is computed, not for later
        reductions by the basis).

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet.S
        [D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)]
        """
        self.context = context = Context(dependent, independent, sort_order)
        context.fraction_free = fraction_free
        # one equation, or several (list, tuple, sympy Tuple, Matrix)
        equations = [S] if isinstance(S, Expr) else list(S)
        # equations that vanish after simplify() give empty LHDPs (#38)
        nonzero = [e for e in (LHDP(s, context, dterms=[]) for s in equations) if e.terms]
        self.S = reorder(nonzero, context, ascending=True)
        unknowns = {d.func for d in context.dependent}
        context.arbitrary_functions = any(
            f.func not in unknowns for s in equations for f in sp.sympify(s).atoms(AppliedUndef)
        )
        context.limits = limits
        try:
            self._complete(context)
            if fraction_free:
                context.fraction_free = False
                for e in self.S:
                    e.make_monic()
                self.S = reorder(self.S, context, ascending=True)
            self.S, dropped = minimize(self.S, context)
        finally:
            context.limits = None
        self._dropped += dropped

    def _complete(self, context: Context) -> None:
        """Autoreduce, complete and add the reduced integrability conditions
        until there is no new one, or S does not change.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet._complete(janet.context)
        >>> janet.S
        [D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)]
        """
        self.S, dropped = _completion(self.S, context)
        self._dropped += dropped

    def representation(self, e: Expr) -> tuple[list[tuple[Expr, tuple[Basic, ...], int]], Expr]:
        """e as a combination of the basis elements and their derivatives.

        Returns (terms, remainder): e = self.combination(terms) + remainder,
        each term (c, variables, j) standing for c times the j-th basis
        element differentiated by variables. The remainder
        is 0 if and only if e follows from the Janet basis, e.g. for every
        equation the basis was computed from. The representation is not
        unique; here the highest reducible term is eliminated first.

        >>> from sympy import *
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> # Schwarz, system (2.25)
        >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
        >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * (y**2) * diff(z, x) - 8 * w * y
        >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * (y**2) * diff(z, y)
        >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
        >>> janet = JanetBasis([g2, g3, g4, g1], (w, z), (x, y))
        >>> for _ in janet.S:
        ...     print(_)
        D(z(x, y), y)
        D(z(x, y), x) + (1/(2*y)) * w(x, y)
        D(w(x, y), y) + (-1/y) * w(x, y)
        D(w(x, y), x)
        >>> terms, remainder = janet.representation(g2)
        >>> for c, variables, j in terms:
        ...     print(c, variables, j)
        1 (x,) 3
        4*y**2 () 2
        -8*y**2 () 1
        >>> remainder
        0
        >>> simplify(janet.combination(terms) - g2)
        0

        Something that does not follow from the basis leaves a remainder:

        >>> janet.representation(diff(z, x, y) + z)[1]
        z(x, y)
        """
        terms, remaining = _reduce_with_cofactors(e, self.S, self.context)
        result = [(c.as_expr(), v, j) for (v, j), c in terms.items() if c]
        return result, sum((t.expression() for t in remaining.values()), sp.S.Zero)

    def assumed_nonzero(self) -> list[Expr]:
        """The factors assumed nonzero in computing the Janet basis.

        Whenever an equation is brought into normal form, it is divided by its
        leading coefficient (fraction free: by what makes its coefficients
        coprime polynomials, and a reduction multiplies it by the leading
        coefficient of the reducing equation). For values of parameters (or
        points) where one of these vanishes, the Janet basis may differ: the
        result is the generic case. Returns the irreducible nonconstant factors of the numerators of
        these coefficients, see nonzero_factors. Factors in the independent
        variables only mark singular points or lines; factors in parameters
        mark special cases that may have a different Janet basis.

        Each equation knows its own share, LHDP.assumptions: the factors of
        its derivation. assumed_nonzero() collects those of the basis
        elements and of the equations dropped on the way (reduced to zero,
        or equal to one kept).

        >>> from sympy import *
        >>> x, y, a = symbols("x y a")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([(a - 1) * diff(z, x) + z, x * diff(z, y) - z], [z], [y, x])
        >>> janet.assumed_nonzero()
        [x, a - 1, -a + x + 1]
        >>> for _ in janet.S:
        ...     print(_)
        z(x, y)

        For a = 1 the first equation is z = 0 itself, with the same result;
        for x = 0 the second one says z = 0. The factor x - a + 1 comes from
        an intermediate equation of the (fraction free) completion; it
        depends on x, so it excludes no special value of a.
        """
        return self._assumptions()[0]

    def _assumptions(self) -> _AssumptionCache:
        """(assumed_nonzero, split_assumptions of it), computed once: the
        assumptions of the basis elements and of the equations dropped on
        the way (#31).

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet._assumptions()
        ([x], ([], [x]))
        """
        if self._assumed is None:
            assumed = frozenset().union(*(e.assumed for e in [*self.S, *self._dropped]))
            # the coefficients themselves: their numerators are polynomials
            # already, as expressions they would be brought together again
            factors = nonzero_factors(a.coeff if isinstance(a, _Factor) else a for a in assumed)
            self._assumed = (factors, split_assumptions(factors, self.context.independent))
        return self._assumed

    def parameter_conditions(self) -> list[list[Expr]]:
        """The special cases of the parameters that the Janet basis excludes.

        Each entry is a list of expressions in the parameters (the symbols
        other than the independent variables) that vanish together exactly
        where one of the factors of assumed_nonzero vanishes identically in
        the independent variables. There the Janet basis may be different.

        >>> from sympy import *
        >>> x, y, a, b = symbols("x y a b")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis(
        ...     [(a * x + b) * diff(z, x) + z, (a - 1) * diff(z, y) - x * z], [z], [y, x]
        ... )
        >>> janet.assumed_nonzero()
        [a - 1, a*x + b]
        >>> janet.parameter_conditions()
        [[a - 1], [a, b]]

        Here no factor vanishes only on points or curves, the Janet basis z = 0
        holds for every x:

        >>> janet.singular_loci()
        []
        """
        return self._assumptions()[1][0]

    def singular_loci(self) -> list[Expr]:
        """The factors of assumed_nonzero that vanish only on points, curves,
        ... of the independent variables, never identically: the Janet basis
        does not hold there, but everywhere else.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet.singular_loci()
        [x]
        """
        return self._assumptions()[1][1]

    def type(self) -> "JanetType":
        """The type of the Janet basis: leading derivatives, parametric
        derivatives, dimension of the solution space and, where Schwarz
        tabulates it, his name of the type, see janet_type.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet.type().dimension
        1
        """
        return janet_type(self.S, self.context)

    def combination(self, terms: Iterable[tuple[Expr, Sequence[Basic], int]]) -> Expr:
        """sum of c * (j-th basis element differentiated by variables) for
        the terms (c, variables, j) of representation.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet.combination([(2, (x,), 0)])
        2*Derivative(z(x, y), x, y)
        """
        result = sp.S.Zero
        for c, variables, j in terms:
            b = self.S[j].expression()
            result += c * (b.diff(*variables) if variables else b)
        return result

    def show(  # pylint: disable=unused-argument
        self, rich: bool = True, short: bool = False, heading: str = ""
    ) -> None:
        """Print the Janet basis with leading derivative first.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet.show(heading="z_y = 0, z_x = x z")
        z_y = 0, z_x = x z
        [z_y]
        [z_x, -x*z]
        """
        if heading:
            print(heading)
        for e in self.S:
            e.show()

    def rank(self) -> Any:
        """The rank of the Janet basis: the dimension of the solution space
        of the system, i.e. the number of parametric derivatives (oo if
        there are infinitely many), type().dimension. For the determining
        equations of a differential equation it is the dimension of its Lie
        algebra of point symmetries.

        Schwarz, system (2.25): only w and z themselves are parametric.

        >>> from sympy import *
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
        >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * (y**2) * diff(z, x) - 8 * w * y
        >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * (y**2) * diff(z, y)
        >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
        >>> JanetBasis([g2, g3, g4, g1], (w, z), (x, y)).rank()
        2

        z_x = 0 leaves z an arbitrary function of y:

        >>> JanetBasis([diff(z, x)], [z], [x, y]).rank()
        oo

        Schwarz calls it the order, so order() is the same:

        >>> JanetBasis([diff(z, x)], [z], [x, y]).order()
        oo
        """
        return self.type().dimension

    order = rank

    def parametric_derivatives(self, max_order: int | None = None) -> list[Expr] | None:
        """The parametric derivatives: those that are no derivative of a
        leading derivative, whose values at a point can be chosen freely;
        their number is the rank. None if there are infinitely many, unless
        max_order is given: then those of total order up to max_order.
        Highest ranked first.

        >>> from sympy import *
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> w = Function("w")(x, y)
        >>> # Schwarz, system (2.25)
        >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
        >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * (y**2) * diff(z, x) - 8 * w * y
        >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * (y**2) * diff(z, y)
        >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
        >>> JanetBasis([g2, g3, g4, g1], (w, z), (x, y)).parametric_derivatives()
        [w(x, y), z(x, y)]
        >>> janet = JanetBasis([diff(z, x)], [z], [x, y])
        >>> janet.parametric_derivatives() is None
        True
        >>> janet.parametric_derivatives(2)
        [Derivative(z(x, y), (y, 2)), Derivative(z(x, y), y), z(x, y)]
        """
        if max_order is None:
            return self.type().parametric
        return [d for d, principal in self._classified_derivatives(max_order) if not principal]

    def principal_derivatives(self, max_order: int) -> list[Expr]:
        """The principal derivatives of total order up to max_order: the
        derivatives of the leading derivatives, which the Janet basis
        determines from the parametric ones. There are always infinitely
        many, hence the bound. Highest ranked first.

        >>> from sympy import *
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> JanetBasis([diff(z, x)], [z], [x, y]).principal_derivatives(2)
        [Derivative(z(x, y), (x, 2)), Derivative(z(x, y), x, y), Derivative(z(x, y), x)]
        """
        return [d for d, principal in self._classified_derivatives(max_order) if principal]

    def _classified_derivatives(self, max_order: int) -> list[tuple[Expr, bool]]:
        """(derivative, is principal) for every derivative of every unknown
        function of total order up to max_order, highest ranked first.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> janet = JanetBasis([z.diff(x) - x * z, z.diff(y)], [z], [x, y])
        >>> janet._classified_derivatives(1)
        [(Derivative(z(x, y), x), True), (Derivative(z(x, y), y), True), (z(x, y), False)]
        """
        context = self.context
        lead = [(b.function, tuple(b.order)) for b in self.S]
        terms: list[tuple[Dterm, bool]] = []
        for f in context.dependent:
            orders = [o for g, o in lead if g == f]
            for o in product(range(max_order + 1), repeat=len(context.independent)):
                if sum(o) <= max_order:
                    principal = any(
                        all(a >= b for a, b in zip(o, lo, strict=True)) for lo in orders
                    )
                    derivative = _derivative(f, o, context)
                    terms.append(
                        (Dterm(coeff=1, derivative=derivative, context=context), principal)
                    )
        terms.sort(key=lambda t: t[0], reverse=True)
        return [(t.derivative, principal) for t, principal in terms]


def nonzero_factors(coefficients: Iterable[Coeff | Expr]) -> list[Expr]:
    """The irreducible nonconstant factors of the numerators of coefficients
    (Coeff or expressions), each once, up to sign, sorted.

    >>> from sympy import symbols
    >>> from delierium.coefficients import Coeff
    >>> x, y = symbols("x y")
    >>> nonzero_factors([Coeff(x**2 - 1), -2 * y, Coeff(3)])
    [y, x - 1, x + 1]
    """
    result: set[Expr] = set()
    for c in coefficients:
        # field numerators are expanded already: no expand() in sring
        expanded = isinstance(c, Coeff) and c.is_field
        if expanded:
            num = c.f.numer.as_expr()
        else:
            num = numer(together(c.as_expr() if isinstance(c, Coeff) else c))
        if num.is_number:
            continue
        # factor in a polynomial ring of just the generators occurring in num
        # (y**n is a plain variable there, where factor_list fails): not in the
        # shared coefficient field, whose generators depend on everything
        # computed before (x may be stored as sqrt(x)**2)
        try:
            factors = [f.as_expr() for f in irreducible_factors(sring(num, expand=not expanded)[1])]
        except (TypeError, PolynomialError, CoercionFailed):
            factors = [num]
        for f in factors:
            if not f.is_number:
                result.add(-f if f.could_extract_minus_sign() else f)
    return sorted(result, key=default_sort_key)


def split_assumptions(
    factors: Iterable[Expr], variables: Sequence[Basic]
) -> tuple[list[list[Expr]], list[Expr]]:
    """Split factors assumed nonzero into parameter conditions and singular
    loci.

    A factor vanishes identically in the variables iff all its coefficients
    w.r.t. them (terms grouped by their part depending on the variables)
    vanish; these coefficients, depending only on the parameters, are one
    parameter condition. If one of them is a nonzero number, the factor never
    vanishes identically and is a singular locus.

    >>> from sympy import exp, symbols
    >>> x, y, a, n = symbols("x y a n")
    >>> split_assumptions([n - 1, x, 2 * a * y**2 - 1, a * x * y + n - 1], [x, y])
    ([[n - 1], [a, n - 1]], [x, 2*a*y**2 - 1])
    >>> split_assumptions([y**n, y, exp(x)], [x, y])
    ([], [y])
    """
    conditions: list[list[Expr]] = []
    loci: list[Expr] = []
    for f in factors:
        groups: dict[Expr, Expr] = {}
        for term in Add.make_args(f.expand()):
            independent, dependent = term.as_independent(*variables, as_Add=False)
            groups[dependent] = groups.get(dependent, sp.S.Zero) + independent
        coefficients = [c for c in groups.values() if c != 0]
        if any(c.is_number for c in coefficients):
            # b**e vanishes where b does; exp(...) nowhere
            while f.is_Pow and not f.base.is_number:
                f = f.base
            if not isinstance(f, ExpBase) and f not in loci:
                loci.append(f)
        else:
            condition = sorted(
                {-c if c.could_extract_minus_sign() else c for c in coefficients},
                key=default_sort_key,
            )
            if condition not in conditions:
                conditions.append(condition)
    return conditions, loci


# assumed_nonzero, parameter_conditions and singular_loci
Assumptions = tuple[list[Expr], list[list[Expr]], list[Expr]]


class LHDPList(list[LHDP]):
    """A list of LHDPs, e.g. a Janet basis, with the factors assumed nonzero
    in computing it (JanetBasis.assumed_nonzero), split into
    parameter_conditions and singular_loci. They are computed by assumptions,
    a function returning the three, when first used."""

    def __init__(
        self, items: Iterable[LHDP] = (), assumptions: Callable[[], Assumptions] | None = None
    ) -> None:
        """The items; assumptions computes (assumed_nonzero, parameter_conditions,
        singular_loci) when first used.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> basis = LHDPList([p], lambda: ([x], [], [x]))
        >>> list(basis), basis._assumptions is not None
        ([D(z(x, y), x) + (-1/x) * z(x, y)], True)
        """
        super().__init__(items)
        self._assumptions = assumptions

    @functools.cached_property
    def _computed(self) -> Assumptions:
        """(assumed_nonzero, parameter_conditions, singular_loci), computed once.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> basis = LHDPList([p], lambda: ([x], [], [x]))
        >>> basis._computed, LHDPList([p])._computed
        (([x], [], [x]), ([], [], []))
        """
        return self._assumptions() if self._assumptions else ([], [], [])

    @property
    def assumed_nonzero(self) -> list[Expr]:
        """The factors assumed nonzero in computing the list.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> basis = LHDPList([p], lambda: ([x], [], [x]))
        >>> basis.assumed_nonzero
        [x]
        """
        return self._computed[0]

    @property
    def parameter_conditions(self) -> list[list[Expr]]:
        """The assumptions on the parameters, see JanetBasis.parameter_conditions.

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> basis = LHDPList([p], lambda: ([x], [], [x]))
        >>> basis.parameter_conditions
        []
        """
        return self._computed[1]

    @property
    def singular_loci(self) -> list[Expr]:
        """The assumptions that vanish only on points, curves, ...

        >>> from sympy import Function, symbols
        >>> x, y = symbols("x y")
        >>> z = Function("z")(x, y)
        >>> ctx = Context([z], [x, y])
        >>> p = LHDP(x * z.diff(x) - z, ctx)
        >>> basis = LHDPList([p], lambda: ([x], [], [x]))
        >>> basis.singular_loci
        [x]
        """
        return self._computed[2]


def _divisor(t: Dterm, S: Sequence[LHDP]) -> int | None:
    """Index of an element of S whose leading derivative t's derivative is a
    derivative of, or None.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> S = [LHDP(z.diff(y), ctx)]
    >>> _divisor(Dterm(1, z.diff(x, y), ctx), S), _divisor(Dterm(1, z.diff(x), ctx), S)
    (0, None)
    """
    for j, b in enumerate(S):
        if b.function == t.function and all(a >= c for a, c in zip(t.order, b.order, strict=True)):
            return j
    return None


def _reduce_with_cofactors(
    e: Expr, S: Sequence[LHDP], context: Context
) -> tuple[OrderedDict[tuple[tuple[Basic, ...], int], Coeff], dict[ComparisonVector, Dterm]]:
    """Reduce e (an expression) modulo the normalized LHDPs S, eliminating
    the highest reducible term first. Returns (terms, remaining):
    terms[(variables, j)] is the coefficient (a Coeff) of S[j] differentiated
    by variables, remaining the irreducible terms by comparison vector, and
    e = sum of the terms + remaining. Nothing is normalized, so the
    coefficients are those of e itself.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> terms, remaining = _reduce_with_cofactors(z.diff(x, y) + z, [LHDP(z.diff(y), ctx)], ctx)
    >>> terms, [str(t) for t in remaining.values()]
    (OrderedDict({((x,), 0): 1}), ['z(x, y)'])
    """
    e = e.simplify().expand()
    if e == 0:
        return OrderedDict(), {}
    lhdp = LHDP.__new__(LHDP)
    lhdp.context = context
    lhdp._init(e)  # pylint: disable=protected-access
    remaining = {t.comparison_vector: t for t in lhdp.terms if t.coeff}
    terms: OrderedDict[tuple[tuple[Basic, ...], int], Coeff] = OrderedDict()
    while True:
        for t in sorted(remaining.values(), reverse=True):
            j = _divisor(t, S)
            if j is not None:
                break
        else:
            return terms, remaining
        b = S[j]
        variables = tuple(
            _variables_of(context, [a - c for a, c in zip(t.order, b.order, strict=True)])
        )
        factor = t.coeff
        key = (variables, j)
        terms[key] = terms[key] + factor if key in terms else factor
        _subtract_terms(remaining, (b.diff(*variables) if variables else b).terms, factor, context)


def _leader_set(*leaders: str) -> frozenset[tuple[int, tuple[int, int]]]:
    """{(function, (x-order, y-order))} from names like "2yy" (z2_yy) or "1".

    >>> sorted(_leader_set("2yy", "1x"))
    [(1, (1, 0)), (2, (0, 2))]
    """
    return frozenset((int(name[0]), (name.count("x"), name.count("y"))) for name in leaders)


# Schwarz, Algorithmic Lie Theory, Tables 2.1 (p. 57), 2.2 (p. 62), 2.3 (p. 63):
# the types of Janet bases with solution spaces of dimension <= 3, for one
# function z1 or two functions z1 < z2 of x < y, ranking grlex; a type is
# characterized by its leading derivatives
SCHWARZ_TYPES = {
    (1, 2): {
        _leader_set("1x", "1y"): "J^(1,2)_1",
        _leader_set("1y", "1xx"): "J^(1,2)_2,1",
        _leader_set("1x", "1yy"): "J^(1,2)_2,2",
        _leader_set("1y", "1xxx"): "J^(1,2)_3,1",
        _leader_set("1xx", "1xy", "1yy"): "J^(1,2)_3,2",
        _leader_set("1x", "1yyy"): "J^(1,2)_3,3",
    },
    (2, 2): {
        _leader_set("1", "2x", "2y"): "J^(2,2)_1,1",
        _leader_set("2", "1x", "1y"): "J^(2,2)_1,2",
        _leader_set("1", "2y", "2xx"): "J^(2,2)_2,1",
        _leader_set("1", "2x", "2yy"): "J^(2,2)_2,2",
        _leader_set("1x", "1y", "2x", "2y"): "J^(2,2)_2,3",
        _leader_set("2", "1y", "1xx"): "J^(2,2)_2,4",
        _leader_set("2", "1x", "1yy"): "J^(2,2)_2,5",
        _leader_set("1", "2y", "2xxx"): "J^(2,2)_3,1",
        _leader_set("1", "2xx", "2xy", "2yy"): "J^(2,2)_3,2",
        _leader_set("1", "2x", "2yyy"): "J^(2,2)_3,3",
        _leader_set("1x", "1y", "2y", "2xx"): "J^(2,2)_3,4",
        _leader_set("1x", "1y", "2x", "2yy"): "J^(2,2)_3,5",
        _leader_set("1y", "2x", "2y", "1xx"): "J^(2,2)_3,6",
        _leader_set("1x", "2x", "2y", "1yy"): "J^(2,2)_3,7",
        _leader_set("2", "1x", "1yyy"): "J^(2,2)_3,8",
        _leader_set("2", "1xx", "1xy", "1yy"): "J^(2,2)_3,9",
        _leader_set("2", "1y", "1xxx"): "J^(2,2)_3,10",
    },
}

JanetType = namedtuple("JanetType", ["leaders", "parametric", "dimension", "name"])


def janet_type(S: Iterable[LHDP], context: Context) -> JanetType:
    """The type of the Janet basis S (LHDPs in context).

    Returns a JanetType: the leading derivatives of S; the parametric
    derivatives, i.e. those that are no derivative of a leading derivative,
    whose initial values may be chosen freely (None if there are infinitely
    many); their number, the dimension of the solution space (oo if
    infinite); and Schwarz's name of the type if his Tables 2.1 - 2.3 cover
    it: one or two functions of two variables, grlex ranking, dimension up to
    3. The functions and variables in context are highest first, so they
    correspond to his (z2, z1) and (y, x).

    Schwarz, Example 2.40, p. 61:

    >>> from sympy import *
    >>> from delierium.matrix_order import Mgrlex
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> S = [
    ...     diff(z, x, 2) - y / (x * (x + y)) * diff(z, y) + diff(z, x) / x,
    ...     diff(z, x, y) + diff(z, y) / (x + y),
    ...     diff(z, y, 2) + diff(z, y) / (x + y),
    ... ]
    >>> t = janet_type(JanetBasis(S, [z], [y, x], Mgrlex).S, Context([z], [y, x], Mgrlex))
    >>> t.leaders
    [Derivative(z(x, y), (y, 2)), Derivative(z(x, y), x, y), Derivative(z(x, y), (x, 2))]
    >>> t.parametric
    [Derivative(z(x, y), y), Derivative(z(x, y), x), z(x, y)]
    >>> t.dimension, t.name
    (3, 'J^(1,2)_3,2')

    Reversing the sign of the last term of the first equation gives a two
    dimensional solution space:

    >>> S[0] = diff(z, x, 2) - y / (x * (x + y)) * diff(z, y) - diff(z, x) / x
    >>> JanetBasis(S, [z], [y, x], Mgrlex).type().name
    'J^(1,2)_2,1'
    """
    leaders = sorted(S, reverse=True)
    lead = [(b.function, tuple(b.order)) for b in leaders]
    parametric: list[tuple[Expr, tuple[int, ...]]] = []
    for f in context.dependent:
        orders = [o for g, o in lead if g == f]
        # finitely many parametric derivatives iff there is a leader that is a
        # pure derivative by each variable (or f itself is a leader)
        pures = [
            [o[i] for o in orders if all(k == 0 for j, k in enumerate(o) if j != i)]
            for i in range(len(context.independent))
        ]
        if not all(pures):
            return JanetType([b.leading_derivative() for b in leaders], None, oo, None)
        bounds = [min(pure) for pure in pures]
        parametric.extend(
            (f, o)
            for o in product(*(range(n) for n in bounds))
            if not any(all(a >= b for a, b in zip(o, lo, strict=True)) for lo in orders)
        )
    parametric_derivatives = [
        t.derivative
        for t in sorted(
            (
                Dterm(coeff=1, derivative=_derivative(f, o, context), context=context)
                for f, o in parametric
            ),
            reverse=True,
        )
    ]
    name = None
    m, n = len(context.dependent), len(context.independent)
    if (m, n) in SCHWARZ_TYPES and context.sort_order in (Mgrlex, Mgrevlex):
        # grlex and grevlex coincide for two variables; the type is given by
        # the minimal leading derivatives (a Janet basis may contain
        # derivatives of them as well, depending on the Janet multipliers)
        minimal = [
            (f, o)
            for f, o in lead
            if not any(
                g == f and p != o and all(a >= b for a, b in zip(o, p, strict=True))
                for g, p in lead
            )
        ]
        schwarz = frozenset((m - context.dependent.index(f), (o[1], o[0])) for f, o in minimal)
        name = SCHWARZ_TYPES[(m, n)].get(schwarz)
    return JanetType(
        [b.leading_derivative() for b in leaders],
        parametric_derivatives,
        len(parametric_derivatives),
        name,
    )


def _derivative(f: Expr, orders: Sequence[int], context: Context) -> Expr:
    """The derivative of f of the given orders (f itself for all 0).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _derivative(z, (2, 0), ctx), _derivative(z, (0, 0), ctx)
    (Derivative(z(x, y), (x, 2)), z(x, y))
    """
    variables = [(v, k) for v, k in zip(context.independent, orders, strict=True) if k]
    return Derivative(f, *variables) if variables else f


def integrability_conditions(
    S: Iterable[Expr],
    dependent: Iterable[Basic],
    independent: Iterable[Basic],
    sort_order: WeightFunction = Mgrevlex,
) -> list[Expr]:
    """The conditions on the coefficients of S for S to be a Janet basis.

    S is a system whose leading derivatives form a Janet basis type, with
    undetermined coefficients (e.g. functions a1(x, y), ...). As in step S5a
    of Schwarz's algorithm JanetBasis (p. 59), its integrability conditions
    are reduced but not added to the system: to keep the type, the
    coefficients of the parametric derivatives in them have to vanish.
    Returns these coefficients, each up to sign, sorted.

    Schwarz, Theorem 2.15, p. 59, type J^(1,2)_1:

    >>> from sympy import *
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> a, b = Function("a")(x, y), Function("b")(x, y)
    >>> integrability_conditions([diff(z, x) + a * z, diff(z, y) + b * z], [z], [y, x])
    [Derivative(a(x, y), y) - Derivative(b(x, y), x)]
    """
    context = Context(dependent, independent, sort_order)
    system = reorder([e for e in (LHDP(s, context) for s in S) if e.terms], context, ascending=True)
    # delierium's Janet multipliers may differ from Schwarz's (the variables
    # are taken in the other order), so the system may first have to be
    # completed by derivatives of its elements; this keeps the type
    system = reorder(complete_system(system, context), context, ascending=True)
    result: set[Expr] = set()
    for ei, n, ej, m in _integrability_pairs(system, context):
        condition = ei.expression().diff(n) - (ej.expression().diff(*m) if m else ej.expression())
        _, remaining = _reduce_with_cofactors(condition, system, context)
        for t in remaining.values():
            c = t.coeff.as_expr().expand()
            if c != 0 and -c not in result:
                result.add(c)
    return sorted(result, key=default_sort_key)


def is_janet_basis_of(
    B: Iterable[Expr | LHDP],
    S: Iterable[Basic],
    dependent: Iterable[Basic],
    independent: Iterable[Basic],
    sort_order: WeightFunction = Mgrevlex,
) -> bool:
    """Check whether B is the Janet basis of the linear system S.

    For a fixed ranking (sort order and order of the dependent and
    independent variables) the fully reduced Janet basis with leading
    coefficients 1 is unique, so B is compared with the Janet basis of S.
    B is normalized first; scaling its elements does not matter.

    Checking only that S reduces to zero modulo B is not enough: that
    shows that S follows from B, but not that B follows from S.

    >>> from sympy import *
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> w = Function("w")(x, y)
    >>> # Schwarz, system (2.24)
    >>> S = [
    ...     diff(w, y) + x * diff(z, y) / (2 * y * (x**2 + y)) - w / y,
    ...     diff(z, x, y) + y * diff(w, y) / x + 2 * y * diff(z, x) / x,
    ...     diff(w, x, y) - 2 * x * diff(z, x, 2) / y - x * diff(w, x) / y**2,
    ...     diff(w, x, y)
    ...     + diff(z, x, y)
    ...     + diff(w, y) / (2 * y)
    ...     - diff(w, x) / y
    ...     + x * diff(z, y) / y
    ...     - w / (2 * y**2),
    ...     diff(w, y, y) + diff(z, x, y) - diff(w, y) / y + w / y**2,
    ... ]
    >>> B = [diff(z, y), diff(z, x) + w / (2 * y), diff(w, y) - w / y, diff(w, x)]
    >>> is_janet_basis_of(B, S, (w, z), (x, y))
    True
    >>> is_janet_basis_of([2 * b for b in B], S, (w, z), (x, y))
    True
    >>> is_janet_basis_of(B[:3], S, (w, z), (x, y))
    False
    >>> # wrong coefficient: w/y instead of w/(2*y)
    >>> is_janet_basis_of([B[0], diff(z, x) + w / y, B[2], B[3]], S, (w, z), (x, y))
    False
    >>> # too strong: S still follows from B, but B has fewer solutions
    >>> is_janet_basis_of([*B, z], S, (w, z), (x, y))
    False
    >>> # B may also be given as LHDPs, e.g. the result of JanetBasis
    >>> is_janet_basis_of(JanetBasis(S, (w, z), (x, y)).S, S, (w, z), (x, y))
    True
    """
    context = Context(dependent, independent, sort_order)
    expected = JanetBasis(S, dependent, independent, sort_order).S
    candidate = [LHDP(b.expression() if isinstance(b, LHDP) else b, context) for b in B]
    candidate = [e for e in candidate if e.terms]
    return sorted(map(str, expected)) == sorted(map(str, candidate))


if __name__ == "__main__":
    import doctest

    doctest.testmod()
