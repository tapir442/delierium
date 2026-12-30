"""Differential polynomials and their reduction: the terms (Dterm) and
linear homogeneous differential polynomials (LHDP) of a Janet basis, the
ranking order, reduction by a system, autoreduction and its fallback when
the coefficients grow (#139). janet_basis builds the Janet basis on them,
involutive completes incrementally (#199).
"""

from collections import OrderedDict
from collections.abc import Callable, Iterable, Sequence
from typing import Any

import sympy as sp
from sympy import Add, Basic, Expr, Mul, Symbol, Tuple

from delierium.coefficients import (
    ONE,
    Coeff,
    CoeffLike,
    cofactors,
    primitive,
)
from delierium.helpers import (
    Derivative,
    ltf,
    show_output,
)
from delierium.matrix_order import Context

__all__ = [
    "LHDP",
    "Dterm",
    "analyze_term",
    "autoreduce",
    "compute_order",
    "function_marker",
    "reduce_by_system",
    "reorder",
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


class _Irreducible:
    """The leading derivatives known not to reduce an equation, for each
    equation (the object: its derivatives never change, only its
    coefficients). Autoreduction starts over after every change; then
    almost every check repeats one done before (CRC 2, 12.1.1.6: 9479
    passes, 918354 reductions by a system for 97 equations, #176).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> known = _Irreducible()
    >>> e = LHDP(z.diff(x) + z, ctx)
    >>> _reduce_by_system(e, [LHDP(z.diff(y), ctx)], ctx, known=known) is e, known.of(e)
    (True, {(0, 1, 1)})
    """

    def __init__(self) -> None:
        # by id, holding the equation so that its id is not reused
        self._leaders: dict[int, tuple[LHDP, set[ComparisonVector]]] = {}

    def of(self, e: LHDP) -> set[ComparisonVector]:
        """The set for e (stored: add to it)."""
        entry = self._leaders.get(id(e))
        if entry is None:
            entry = self._leaders[id(e)] = (e, set())
        return entry[1]


def _reduce_by_system(
    e: LHDP, S: list[LHDP], context: Context, skip: int = 0, known: _Irreducible | None = None
) -> LHDP:
    """reduce_by_system, but an e that reduces to zero gives an empty LHDP
    (falsy) with the assumptions its vanishing depends on. e is known to be
    irreducible by S[:skip] (only until it changes), and by the leading
    derivatives known records for it; known is updated.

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
            leaders = known.of(e) if known is not None else None
            for dp in S[first:]:
                if leaders is not None and dp.comparison_vector in leaders:
                    continue
                enew = _reduce(e, dp, context)
                if context.limits is not None:
                    context.limits.check()
                if not enew:
                    return enew
                if enew is not e:
                    e, first = enew, 0
                    changed = True
                    break
                if leaders is not None:
                    leaders.add(dp.comparison_vector)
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
            if e2.context.limits is not None:
                e2.context.limits.combine(t.coeff, lc)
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
        if context.limits is not None:
            # large coefficients: one reduction can take minutes
            context.limits.combine(dterm.coeff, factor)
        subtrahend = dterm.coeff * factor if scaled else dterm.coeff
        key = dterm.comparison_vector
        hit = remaining.get(key)
        if hit is None:
            remaining[key] = Dterm(coeff=-subtrahend, derivative=dterm.derivative, context=context)
        elif hit.coeff == subtrahend:
            del remaining[key]
        else:
            if context.limits is not None:
                context.limits.combine(hit.coeff, subtrahend)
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


def _check_growth(e: LHDP, reduced: LHDP, terms: int = 0) -> None:
    """_GrowthError if reducing e gave many more coefficient terms (#139).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _check_growth(LHDP(z.diff(x), ctx), LHDP(z.diff(y), ctx))
    """
    if not reduced or reduced is e:
        return
    terms = terms or GROWTH_TERMS
    size = _size(reduced)
    if size > terms and size > GROWTH * _size(e):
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
    known = _Irreducible()
    ordered = False  # S as given; after a pass: ascending
    while i + 1 < len(equations):
        # after an unchanged pass the rest is irreducible by the head it had:
        # if that is still equations[:i], only equations[i] can reduce it first
        head = equations[: i + 1]
        unchanged = len(reduced_by) == i and all(
            a is b for a, b in zip(head, reduced_by, strict=False)
        )
        equations, changed, dropped_now = _autoreduce_pass(
            head,
            equations[i + 1 :],
            context,
            skip=i if unchanged else 0,
            check=check,
            known=known,
            ordered=ordered,
        )
        ordered = True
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
    head: list[LHDP],
    rest: list[LHDP],
    context: Context,
    skip: int = 0,
    check: bool = False,
    known: _Irreducible | None = None,
    ordered: bool = False,
) -> tuple[list[LHDP], bool, list[LHDP]]:
    """One pass of autoreduce: rest reduced by head; (the equations
    ascending, whether one was reduced, the ones dropped). rest is known to
    be irreducible by head[:skip]; ordered: head + rest is ascending.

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
        reduced = _reduce_by_system(e, head, context, skip, known)
        if check:
            _check_growth(e, reduced)
        # identity first: a pass over many equations changes few (CRC 2,
        # 12.1.1.6: 9479 passes, #176)
        changed = changed or (reduced is not e and e != reduced)
        (new if reduced else dropped).append(reduced)
    if not changed and ordered:
        # an equation irreducible by head is none of them (its leader would
        # reduce it), and the order is kept
        return head + new, False, dropped
    # a set: e in head on the list took 15 million __eq__ calls over the catalogue
    in_head = set(head)
    dropped += [e for e in new if e in in_head]
    return (
        reorder(head + [e for e in new if e not in in_head], context, ascending=True),
        changed,
        dropped,
    )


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
    # the same function: the same marker in the comparison vectors, much
    # cheaper than comparing the functions
    n = len(context.independent)
    while True:
        for term in e.terms[1:]:
            marker = term.comparison_vector[n:]
            g = next(
                (
                    g
                    for g in basis
                    if g.comparison_vector[n:] == marker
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
