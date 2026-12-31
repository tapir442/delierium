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
from sympy import Add, Basic, Expr, default_sort_key, numer, oo, together
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.exponential import ExpBase
from sympy.polys.polyerrors import CoercionFailed, PolynomialError
from sympy.polys.rings import sring

from delierium.coefficients import (
    ONE,
    Coeff,
    fresh_field,
    irreducible_factors,
)
from delierium.helpers import (
    Derivative,
)
from delierium.involutive import involutive_completion
from delierium.lhdp import (  # noqa: F401 (re-exported)
    GROWTH,
    GROWTH_TERMS,
    LHDP,
    ComparisonVector,
    Dterm,
    Order,
    _as_exprs,
    _autoreduce,
    _autoreduce_pass,
    _autoreduce_rank_order,
    _autoreduce_smallest_first,
    _canonical_derivatives,
    _check_growth,
    _derivative_by,
    _expanded_in_unknowns,
    _Factor,
    _GrowthError,
    _reduce,
    _reduce_by_system,
    _reduce_inner,
    _reduce_tail,
    _size,
    _subtract_derivative,
    _subtract_terms,
    _vanished,
    _variables_of,
    analyze_term,
    autoreduce,
    compute_order,
    function_marker,
    reduce_by_system,
    reorder,
)
from delierium.matrix_order import Context, Mgrevlex, Mgrlex, WeightFunction
from delierium.multipliers import (
    MultiplierClass,
    in_janet_class,
    janet_completion,
    vec_multipliers,
)

from .lists import contains_all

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

# JanetBasis._assumptions: (the factors, split_assumptions of them)
_AssumptionCache = tuple[list[Expr], tuple[list[list[Expr]], list[Expr]]]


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
        if not contains_all(orders, wanted):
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
    """A JanetBasis computation stopped by its timeout, max_order or
    max_terms: limit names the limit, progress (Progress) tells how far it got.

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
    check() after every reduction (the timeout), in_time() for every term in
    a reduction, observe() after every completion pass (max_order, the progress
    callback). The product of two coefficients is not interrupted, but not begun
    if it has more than max_terms terms before they are collected.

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
        max_terms: int | None = None,
    ) -> None:
        self.timeout, self.max_order, self.callback = timeout, max_order, progress
        self.max_terms = max_terms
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
        self.in_time()

    def combine(self, a: Coeff, b: Coeff) -> None:
        """Before a and b are multiplied, or one subtracted from the other: in_time(),
        and LimitExceededError if numerators and denominators are too large.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> limits = _Limits(None, None, None, max_terms=5)
        >>> limits.combine(Coeff(x + y), Coeff(x - y))
        >>> limits.combine(Coeff(x + y + 1), Coeff(x - y))
        Traceback (most recent call last):
        ...
        delierium.janet_basis.LimitExceededError: max_terms exceeded after 0 passes, ...
        """
        self.in_time()
        if self.max_terms is None or a.f is None or b.f is None:
            return
        sizes = [max(len(c.f.numer), len(c.f.denom)) for c in (a, b)]
        if sizes[0] * sizes[1] > self.max_terms:
            raise LimitExceededError("max_terms", self.progress())

    def in_time(self) -> None:
        """LimitExceededError if the timeout has passed.

        >>> _Limits(timeout=None, max_order=None, progress=None).in_time()
        """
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
        self.in_time()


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
    >>> S, dropped = _completion([LHDP(z.diff(x) - x * z, ctx), LHDP(z.diff(y), ctx)], ctx)
    >>> S, [e.assumptions for e in dropped]
    ([D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)], [frozenset(), frozenset({x})])
    """
    state = _Completion(tuple(S))
    if context.limits is not None:
        context.limits.observe(state.S, passes=0)
    # Gerdt-Blinkov first (#199): mostly complete already, so the passes
    # below only confirm it. If its coefficients grow, the passes alone (#139)

    try:
        T, dropped = involutive_completion(state.S, context)
        state = _Completion(tuple(T), tuple(dropped))
    except _GrowthError:
        pass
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

    def __init__(  # pylint: disable=too-many-arguments
        self,
        S: Basic | Iterable[Basic],
        dependent: Iterable[Basic],
        independent: Iterable[Basic],
        sort_order: WeightFunction = Mgrevlex,
        fraction_free: bool = True,
        *,
        timeout: float | None = None,
        max_order: int | None = None,
        max_terms: int | None = None,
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
              (#20); the timeout is checked for every term of a reduction
            * max_terms: stop likewise before a product of coefficients of more
              terms; the timeout does not interrupt such a product (#155)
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
        if any(v is not None for v in (timeout, max_order, max_terms, progress)):
            limits = _Limits(timeout, max_order, progress, max_terms)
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
        [x, a - 1]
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
