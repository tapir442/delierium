"""Gerdt-Blinkov's incremental completion of a linear system to a Janet
basis (#199), with Janet trees for the divisors and multipliers (#161).

janet_basis._completion runs it before its passes, which confirm the
result; if the coefficients grow (#139) it gives up and the passes do it all.
"""

from collections.abc import Callable, Iterable, Sequence

from delierium.helpers import PriorityQueue
from delierium.lhdp import (
    LHDP,
    Dterm,
    _check_growth,
    _reduce_tail,
    _subtract_derivative,
    _variables_of,
    reorder,
)
from delierium.matrix_order import Context
from delierium.multipliers import JanetTree

__all__ = ["involutive_completion"]


def involutive_completion(S: Iterable[LHDP], context: Context) -> tuple[list[LHDP], list[LHDP]]:
    """Incremental completion (Gerdt, Blinkov; #199), see
    _InvolutiveCompletion: the system T (ascending) and the equations
    dropped. T is checked by the passes of _completion.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> involutive_completion([LHDP(z.diff(x) - x * z, ctx), LHDP(z.diff(y), ctx)], ctx)[0]
    [D(z(x, y), y), D(z(x, y), x) + (-x) * z(x, y)]
    """
    completion = _InvolutiveCompletion(context)
    for e in S:
        completion.push(e, tuple(e.order))
    return completion.run()


# the incremental completion gives up on coefficients larger than this
# (#139): early, since the passes start over (catalogue Janet bases with
# 5000: 65.5 s, 2000: 59.1 s; CRC 2, 12.2.2 4.3 -> 1.5 s, #176)
GB_GROWTH_TERMS = 2000


class _InvolutiveCompletion:
    """Gerdt-Blinkov's InvolutiveBasis for linear systems (#199).

    The equations and the prolongations by nonmultipliers wait in a queue,
    the lowest leading derivative first, each with the leading derivative of
    its ancestor (the equation it was prolonged from, before any change of
    the leading derivative). Each is reduced involutively by the system T: a
    term only by the element whose leading derivative gives it by its
    multiplicative variables. Unless it vanishes it is added to T; the
    elements whose leading derivative is a derivative of the new one go back
    to the queue, and the tails are reduced, as autoreduce would.

    Gerdt-Blinkov's criterion C2 skips a prolongation whose involutive
    divisor's ancestor and its own ancestor have a lcm of lower order than
    its leading derivative. For linear PDEs it is a heuristic: it saves 7 %
    on the catalogue, and in 5 of its 1352 systems it skips a condition that
    is needed, which the passes of _completion then add. (C1, the product
    criterion, does not hold for PDEs with variable coefficients.)

    The Janet divisors and multipliers come from a Janet tree per unknown
    function (#161).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> c = _InvolutiveCompletion(ctx)
    >>> c.push(LHDP(z.diff(x, y), ctx), (1, 1))
    >>> c.push(LHDP(z.diff(y), ctx), (0, 1))
    >>> c.run()[0]
    [D(z(x, y), y)]
    """

    def __init__(self, context: Context) -> None:
        self.context = context
        self.queue = PriorityQueue(context.gt)
        self.T: list[LHDP] = []
        self.dropped: list[LHDP] = []
        self.n = len(context.independent)
        # per element of T, by id (the elements are alive while in T)
        self.ancestor: dict[int, tuple[int, ...]] = {}
        self.prolonged: dict[int, set[int]] = {}  # nonmultipliers done
        # the Janet tree of T's leading derivatives, per function marker (#161)
        self.trees: dict[tuple[int, ...], JanetTree] = {}

    def push(self, e: LHDP, ancestor: tuple[int, ...]) -> None:
        """Queue e with the leading derivative of its ancestor."""
        self.queue.push(e.comparison_vector, (e, ancestor))

    def run(self) -> tuple[list[LHDP], list[LHDP]]:
        """Complete: T (ascending) and the equations dropped."""
        while self.queue:
            e, ancestor = self.queue.pop()
            if self._criterion(e, ancestor):
                continue
            h = _involutive_reduce(e, self._term_divisor, self.context)
            _check_growth(e, h, GB_GROWTH_TERMS)
            if not h or h in self.T:
                self.dropped.append(h)
                continue
            self._insert(h, ancestor if h.order == e.order else tuple(h.order))
        return self.T, self.dropped

    def _term_divisor(self, term: Dterm) -> LHDP | None:
        """The element of T whose leading derivative is the Janet divisor of
        the term's derivative, if any."""
        tree = self.trees.get(term.comparison_vector[self.n :])
        return None if tree is None else tree.divisor(term.order)

    def _divisor(self, e: LHDP) -> LHDP | None:
        """The involutive divisor of e's leading derivative in T, if any."""
        return self._term_divisor(e.terms[0])

    def _criterion(self, e: LHDP, ancestor: tuple[int, ...]) -> bool:
        """C2: e is a prolongation whose condition with its involutive
        divisor g follows from one at lcm(ancestor of e, ancestor of g),
        which is of lower order than e."""
        if tuple(e.order) == ancestor:
            return False
        g = self._divisor(e)
        if g is None:
            return False
        lcm = [max(a, b) for a, b in zip(ancestor, self.ancestor[id(g)], strict=True)]
        return sum(lcm) < sum(e.order)

    def _insert(self, h: LHDP, ancestor: tuple[int, ...]) -> None:
        """Add h to T, the elements it makes reducible back to the queue,
        tails reduced; queue the new prolongations."""
        context, n = self.context, self.n
        marker = h.comparison_vector[n:]
        keep = []
        for g in self.T:
            if g.comparison_vector[n:] == marker and _is_derivative_of(g.order, h.order):
                self.push(g, self.ancestor[id(g)])
                self._forget(g)
            else:
                keep.append(g)
        # tails reduced, as autoreduce does in the passes: the tails of T
        # end up in every prolongation
        h = _reduced_tail(h, keep, context)
        for k, g in enumerate(keep):
            if any(
                t.comparison_vector[n:] == marker and _is_derivative_of(t.order, h.order)
                for t in g.terms[1:]
            ):
                new = _reduced_tail(g, [*keep, h], context)
                _check_growth(g, new, GB_GROWTH_TERMS)
                if new is not g:
                    self.ancestor[id(new)] = self.ancestor.pop(id(g))
                    self.prolonged[id(new)] = self.prolonged.pop(id(g))
                    keep[k] = new
        self.T = reorder([*keep, h], context, ascending=True)
        self.ancestor[id(h)], self.prolonged[id(h)] = ancestor, set()
        if context.limits is not None:
            context.limits.observe(self.T, passes=context.limits.passes)
        self._prolong(marker)

    def _forget(self, g: LHDP) -> None:
        """Drop g's entries (g leaves T)."""
        self.ancestor.pop(id(g), None)
        self.prolonged.pop(id(g), None)

    def _prolong(self, marker: tuple[int, ...]) -> None:
        """The Janet trees of T anew; queue the prolongations by
        nonmultipliers not done yet of the elements of one function
        (marker), whose multipliers changed."""
        n = self.n
        by_function: dict[tuple[int, ...], list[tuple[Sequence[int], LHDP]]] = {}
        for g in self.T:
            by_function.setdefault(g.comparison_vector[n:], []).append((g.order, g))
        self.trees = {k: JanetTree(v) for k, v in by_function.items()}
        for g, multipliers in self.trees[marker].multipliers().items():
            done = self.prolonged[id(g)]
            for v in range(n):
                if v not in multipliers and v not in done:
                    done.add(v)
                    self.push(g.diff(self.context.independent[v]), self.ancestor[id(g)])


def _reduced_tail(e: LHDP, basis: list[LHDP], context: Context) -> LHDP:
    """e with its tail reduced by the basis, normalized; e itself if
    nothing is reducible.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> _reduced_tail(LHDP(z.diff(x, 2) + z.diff(x, y), ctx), [LHDP(z.diff(y) - z, ctx)], ctx)
    D(z(x, y), (x, 2)) + D(z(x, y), x)
    """
    deferred, context.defer_normalize = context.defer_normalize, True
    try:
        new = _reduce_tail(e, basis, context)
    finally:
        context.defer_normalize = deferred
    if new is not e:
        new.normalize()
    return new


def _involutive_reduce(e: LHDP, divisor: Callable[[Dterm], LHDP | None], context: Context) -> LHDP:
    """e reduced involutively: each term only by its Janet divisor, the
    element divisor(term) whose leading derivative gives the term's by
    multiplicative variables. An empty LHDP if e reduces to zero.

    >>> from sympy import Function, symbols
    >>> from delierium.multipliers import JanetTree
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> ctx = Context([z], [x, y])
    >>> zx, zy = LHDP(z.diff(x), ctx), LHDP(z.diff(y), ctx)
    >>> e = LHDP(z.diff(x, y) + z, ctx)
    >>> _involutive_reduce(
    ...     e, lambda t: JanetTree([(zx.order, zx), (zy.order, zy)]).divisor(t.order), ctx
    ... )
    z(x, y)
    >>> _involutive_reduce(e, lambda t: None, ctx)
    D(z(x, y), x, y) + z(x, y)
    """
    original = e
    deferred, context.defer_normalize = context.defer_normalize, True
    try:
        while True:
            for term in e.terms:
                g = divisor(term)
                if g is not None:
                    break
            else:
                break
            dif = [a - b for a, b in zip(term.order, g.order, strict=True)]
            e = _subtract_derivative(e, g, term.coeff, _variables_of(context, dif))
            if context.limits is not None:
                context.limits.check()
            if not e:
                return e
    finally:
        context.defer_normalize = deferred
    if e is not original and not deferred:
        e.normalize()
    return e


def _is_derivative_of(m: Sequence[int], n: Sequence[int]) -> bool:
    """Whether the derivative with orders m is one of that with orders n.

    >>> _is_derivative_of([1, 1], [1, 0]), _is_derivative_of([1, 0], [0, 1])
    (True, False)
    """
    return all(a >= b for a, b in zip(m, n, strict=True))
