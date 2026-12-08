"""List functions of the Wolfram Language without a counterpart in itertools,
more-itertools or the builtins (#231).

The rest of the Wolfram Language list functions map directly to Python; the table is in
issue #231 (Map -> map, Tuples -> itertools.product, DeleteDuplicates ->
more_itertools.unique_everseen, GatherBy -> more_itertools.map_reduce, ...).
"""

from collections import defaultdict
from collections.abc import Callable, Hashable, Iterable, Sequence
from fractions import Fraction
from itertools import islice, product
from typing import Any

__all__ = [
    "array",
    "bin_counts",
    "contains_all",
    "contains_any",
    "contains_exactly",
    "contains_none",
    "contains_only",
    "count_distinct",
    "differences",
    "flatten_at",
    "groupings",
    "pad_left",
    "part",
    "position_index",
    "positions",
    "replace_part",
    "rotate_left",
    "rotate_right",
    "sequence_count",
    "sequence_split",
    "subdivide",
]


# ---------------------------------------------------------------- restructuring


def pad_left[T](items: Sequence[T], n: int, fill: T) -> list[T]:
    """PadLeft: items padded on the left with fill to length n; truncated from the left
    if longer.

    >>> pad_left([1, 2], 4, 0)
    [0, 0, 1, 2]
    >>> pad_left([1, 2, 3], 2, 0)
    [2, 3]
    """
    items = list(items)
    if len(items) >= n:
        return items[len(items) - n :]
    return [fill] * (n - len(items)) + items


def rotate_left[T](items: Sequence[T], k: int = 1) -> list[T]:
    """RotateLeft: the elements cyclically shifted k places to the left.

    >>> rotate_left([1, 2, 3, 4])
    [2, 3, 4, 1]
    >>> rotate_left([1, 2, 3, 4], -1)
    [4, 1, 2, 3]
    >>> rotate_left([], 3)
    []
    """
    items = list(items)
    if not items:
        return items
    k %= len(items)
    return items[k:] + items[:k]


def rotate_right[T](items: Sequence[T], k: int = 1) -> list[T]:
    """RotateRight: the elements cyclically shifted k places to the right.

    >>> rotate_right([1, 2, 3, 4])
    [4, 1, 2, 3]
    """
    return rotate_left(items, -k)


def flatten_at(items: Sequence[Any], *indices: int) -> list[Any]:
    """FlattenAt: the sublists at the given positions spliced into the list.

    >>> flatten_at([1, [2, 3], 4, [5]], 1)
    [1, 2, 3, 4, [5]]
    >>> flatten_at([1, [2, 3], 4, [5]], 1, -1)
    [1, 2, 3, 4, 5]
    """
    at = {i % len(items) for i in indices}
    out: list[Any] = []
    for i, x in enumerate(items):
        if i in at:
            out.extend(x)
        else:
            out.append(x)
    return out


def groupings(items: Sequence[Any], arity: int = 2) -> list[Any]:
    """Groupings: every way to group the elements, in order, into a tree whose inner
    nodes have the given arity (tuples).

    >>> groupings([1, 2, 3])
    [(1, (2, 3)), ((1, 2), 3)]
    >>> len(groupings([1, 2, 3, 4, 5]))
    14
    >>> groupings([1, 2, 3], 3)
    [(1, 2, 3)]
    """
    items = list(items)

    def trees(seq: list[Any]) -> list[Any]:
        if len(seq) == 1:
            return [seq[0]]
        out: list[Any] = []
        for cut in _compositions(len(seq), arity):
            parts, k = [], 0
            for size in cut:
                parts.append(trees(seq[k : k + size]))
                k += size
            out.extend(tuple(t) for t in product(*parts))
        return out

    return trees(items)


def _compositions(n: int, k: int) -> list[tuple[int, ...]]:
    """The ways to write n as an ordered sum of k positive integers.

    >>> _compositions(3, 2)
    [(1, 2), (2, 1)]
    """
    if k == 1:
        return [(n,)]
    return [(i, *rest) for i in range(1, n - k + 2) for rest in _compositions(n - i, k - 1)]


# ---------------------------------------------------------------- nested lists


def part(nested: Any, path: Sequence[int]) -> Any:
    """Part with an index path: nested[i][j]...

    >>> part([[1, 2], [3, [4, 5]]], (1, 1, 0))
    4
    """
    for i in path:
        nested = nested[i]
    return nested


def positions(
    nested: Any, predicate: Callable[[Any], bool], *, leaves_only: bool = False
) -> list[tuple[int, ...]]:
    """Position: the index paths of all elements, at every level of nested lists and
    tuples, for which predicate is true (outer before inner).

    >>> positions([1, [2, 3], [[4]]], lambda x: x == 4)
    [(2, 0, 0)]
    >>> positions([1, [2, 3]], lambda x: isinstance(x, list))
    [(1,)]
    """
    out: list[tuple[int, ...]] = []

    def walk(x: Any, path: tuple[int, ...]) -> None:
        container = isinstance(x, (list, tuple))
        if path and (not leaves_only or not container) and predicate(x):
            out.append(path)
        if container:
            for i, y in enumerate(x):
                walk(y, (*path, i))

    walk(nested, ())
    return out


def replace_part[T](items: Sequence[T], replacements: dict[int, T]) -> list[T]:
    """ReplacePart: a copy with the elements at the given positions replaced.

    >>> replace_part(["a", "b", "c"], {0: "x", -1: "z"})
    ['x', 'b', 'z']
    """
    out = list(items)
    for i, value in replacements.items():
        out[i] = value
    return out


def array(f: Callable[..., Any], *dims: int, origin: int = 0) -> list[Any]:
    """Array: the nested list of f(i, j, ...) for the given dimensions.

    >>> array(lambda i, j: 10 * i + j, 2, 3)
    [[0, 1, 2], [10, 11, 12]]
    >>> array(lambda i: i * i, 3, origin=1)
    [1, 4, 9]
    """

    def build(prefix: tuple[int, ...], rest: tuple[int, ...]) -> list[Any]:
        if len(rest) == 1:
            return [f(*prefix, i) for i in range(origin, origin + rest[0])]
        return [build((*prefix, i), rest[1:]) for i in range(origin, origin + rest[0])]

    return build((), dims)


def position_index(items: Iterable[Hashable]) -> dict[Hashable, list[int]]:
    """PositionIndex: each distinct element with the positions where it occurs.

    >>> position_index("abac")
    {'a': [0, 2], 'b': [1], 'c': [3]}
    """
    out: dict[Hashable, list[int]] = defaultdict(list)
    for i, x in enumerate(items):
        out[x].append(i)
    return dict(out)


# ---------------------------------------------------------------- sequences


def sequence_count(items: Sequence[Any], sub: Sequence[Any], *, overlaps: bool = False) -> int:
    """SequenceCount: how often sub occurs as a contiguous subsequence.

    >>> sequence_count([1, 1, 1, 2, 1, 1], [1, 1])
    2
    >>> sequence_count([1, 1, 1, 2, 1, 1], [1, 1], overlaps=True)
    3
    """
    items, sub = list(items), list(sub)
    n, k, i, count = len(items), len(sub), 0, 0
    while k and i + k <= n:
        if items[i : i + k] == sub:
            count += 1
            i += 1 if overlaps else k
        else:
            i += 1
    return count


def sequence_split(items: Sequence[Any], sub: Sequence[Any]) -> list[list[Any]]:
    """SequenceSplit: the runs between the (non-overlapping) occurrences of sub;
    empty runs are dropped.

    >>> sequence_split([1, 2, 0, 0, 3, 0, 0, 4], [0, 0])
    [[1, 2], [3], [4]]
    """
    items, sub = list(items), list(sub)
    out: list[list[Any]] = []
    run: list[Any] = []
    i, k = 0, len(sub)
    while i < len(items):
        if k and items[i : i + k] == sub:
            if run:
                out.append(run)
            run = []
            i += k
        else:
            run.append(items[i])
            i += 1
    if run:
        out.append(run)
    return out


# ---------------------------------------------------------------- counting


def differences(items: Sequence[Any], order: int = 1) -> list[Any]:
    """Differences: successive differences, repeated order times.

    >>> differences([1, 4, 9, 16])
    [3, 5, 7]
    >>> differences([1, 4, 9, 16], 2)
    [2, 2]
    """
    out = list(items)
    for _ in range(order):
        out = [b - a for a, b in zip(out, islice(out, 1, None), strict=False)]
    return out


def subdivide(a: Any, b: Any, n: int) -> list[Any]:
    """Subdivide: n + 1 equally spaced values from a to b, exact for integers and
    fractions.

    >>> subdivide(0, 1, 4)
    [Fraction(0, 1), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1, 1)]
    >>> subdivide(0.0, 1.0, 2)
    [0.0, 0.5, 1.0]
    """
    if all(isinstance(v, (int, Fraction)) for v in (a, b)):
        a, b = Fraction(a), Fraction(b)
    return [a + (b - a) * k / n for k in range(n + 1)]


def bin_counts(values: Iterable[float], start: float, stop: float, width: float) -> list[int]:
    """BinCounts: how many values fall into each bin [start + k width, start + (k+1) width)
    below stop.

    >>> bin_counts([0.5, 1.2, 1.7, 3.0, 9], 0, 4, 1)
    [1, 2, 0, 1]
    """
    n = round((stop - start) / width)
    counts = [0] * n
    for v in values:
        k = int((v - start) // width)
        if 0 <= k < n:
            counts[k] += 1
    return counts


def count_distinct(items: Iterable[Hashable]) -> int:
    """CountDistinct: the number of distinct elements.

    >>> count_distinct([1, 2, 1, 3])
    3
    """
    return len(set(items))


# ---------------------------------------------------------------- predicates


def contains_all(items: Iterable[Hashable], required: Iterable[Hashable]) -> bool:
    """ContainsAll: every element of required is in items.

    >>> contains_all([1, 2, 3], [3, 1])
    True
    """
    return set(required) <= set(items)


def contains_any(items: Iterable[Hashable], candidates: Iterable[Hashable]) -> bool:
    """ContainsAny: some element of candidates is in items.

    >>> contains_any([1, 2, 3], [4, 2])
    True
    """
    return not set(items).isdisjoint(candidates)


def contains_none(items: Iterable[Hashable], excluded: Iterable[Hashable]) -> bool:
    """ContainsNone: no element of excluded is in items.

    >>> contains_none([1, 2, 3], [4, 5])
    True
    """
    return set(items).isdisjoint(excluded)


def contains_only(items: Iterable[Hashable], allowed: Iterable[Hashable]) -> bool:
    """ContainsOnly: every element of items is in allowed.

    >>> contains_only([1, 1, 2], [1, 2, 3])
    True
    """
    return set(items) <= set(allowed)


def contains_exactly(items: Iterable[Hashable], other: Iterable[Hashable]) -> bool:
    """ContainsExactly: items and other have the same distinct elements.

    >>> contains_exactly([1, 2, 2], [2, 1])
    True
    """
    return set(items) == set(other)
