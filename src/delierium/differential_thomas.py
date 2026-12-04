"""Differential Thomas decomposition: a system of polynomial partial
differential equations and inequations split into simple systems with
disjoint solution sets (#58, stage 3).

Bächler, Gerdt, Lange-Hegermann, Robertz, *Algorithmic Thomas
decomposition of algebraic and differential systems*, J. Symb. Comp. 47
(2012), arXiv:1108.0817, section 3: the algebraic decomposition
(Algorithm 2.25, thomas.py) with Janet division, the differential
InsertEquation (3.2) and Reduce (3.3).

The jet variables u_J are the generators of a polynomial ring, ranked by
an orderly or elimination ranking; the parameters (constants) below them
and the independent variables lowest. The independent variables are the
coefficient field F = Q(x, ...): a nonzero polynomial in them alone is
never split on (Example 3.10 of the paper models that differently). The
jets are truncated at an order bound, which is raised when a
prolongation exceeds it.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, replace
from functools import cache
from itertools import product

from sympy import Basic, Derivative, Dummy, Expr, S, Symbol
from sympy.core.function import AppliedUndef

from delierium.thomas import Pol, _decompose, _Ring, _System, _system_key

__all__ = ["DifferentialSystem", "differential_thomas_decomposition"]

type _Jet = tuple[int, tuple[int, ...]]  # (function index, multi-index)

# jets beyond the order of the input at the start; raised by 2 when exceeded
_SLACK = 2


@dataclass
class DifferentialSystem:
    """A differential simple system: equations (expr = 0) and inequations
    (expr != 0), highest leader first. The equations are Janet-involutive:
    their reductive prolongations give every derivative of their leaders
    (passive in the sense of Janet), and every solution of the lower part
    extends."""

    equations: list[Expr]
    inequations: list[Expr]

    def __str__(self) -> str:
        """The equations and inequations, highest leader first.

        >>> from sympy import Function, symbols
        >>> x = symbols("x")
        >>> u = Function("u")(x)
        >>> print(DifferentialSystem([u.diff(x) - u], [u]))
        {-u(x) + Derivative(u(x), x) = 0, u(x) != 0}
        """
        parts = [f"{e} = 0" for e in self.equations] + [f"{e} != 0" for e in self.inequations]
        return "{" + ", ".join(parts) + "}"


class _OrderBoundError(Exception):
    """A prolongation beyond the jets of the ring."""


def _orderly(jet: _Jet) -> tuple:
    """The orderly ranking: the order first, then the function (the first
    listed highest), then the multi-index from the last derivation.

    >>> _orderly((0, (1, 0))) < _orderly((0, (0, 1))) < _orderly((0, (2, 0)))
    True
    """
    f, J = jet
    return (sum(J), -f, tuple(reversed(J)))


def _elimination(jet: _Jet) -> tuple:
    """The elimination ranking: every jet of a function listed earlier is
    higher, then orderly.

    >>> _elimination((1, (5, 0))) < _elimination((0, (0, 0)))
    True
    """
    f, J = jet
    return (-f, sum(J), tuple(reversed(J)))


class _DifferentialRing(_Ring):
    """Jets of the functions up to an order, the parameters and the
    independent variables, with the total derivations and Janet division."""

    reduce_coefficients = "when smaller"  # see _reduce_fully

    def __init__(
        self,
        names: Sequence[str],
        independent: Sequence[Symbol],
        parameters: Sequence[Symbol],
        order: int,
        ranking: str | Sequence[int],
    ) -> None:
        """The ring of the jets up to order.

        >>> from sympy import symbols
        >>> x, t = symbols("x t")
        >>> ring = _DifferentialRing(["u"], [x, t], [], 1, "orderly")
        >>> [str(v) for v in ring.variables]
        ['_u_0_1', '_u_1_0', '_u_0_0', 'x', 't']
        """
        n = len(independent)
        if isinstance(ranking, str):
            key = {"orderly": _orderly, "elimination": _elimination}[ranking]
        else:  # the block of each function, 0 the highest; orderly within

            def key(jet: _Jet) -> tuple:
                return (-ranking[jet[0]], *_orderly(jet))

        jets = [
            (f, J)
            for f in range(len(names))
            for J in product(range(order + 1), repeat=n)
            if sum(J) <= order
        ]
        jets.sort(key=key, reverse=True)
        self.symbol: dict[_Jet, Symbol] = {
            j: Dummy(f"{names[j[0]]}_{'_'.join(map(str, j[1]))}") for j in jets
        }
        self.jet: dict[Symbol, _Jet] = {s: j for j, s in self.symbol.items()}
        self.independent = list(independent)
        self.order = order
        super().__init__([*(self.symbol[j] for j in jets), *parameters, *independent])
        self.prolongation = cache(self._compute_prolongation)

    def is_coefficient(self, x: Symbol) -> bool:
        """The independent variables are the coefficient field.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> _DifferentialRing(["u"], [x], [], 1, "orderly").is_coefficient(x)
        True
        """
        return x in self.independent

    def total_derivative(self, p: Pol, i: int) -> Pol:
        """D_i p, primitive; _OrderBoundError if it needs jets beyond the ring.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> ring = _DifferentialRing(["u"], [x], [], 2, "orderly")
        >>> u0, u1 = ring.symbol[(0, (0,))], ring.symbol[(0, (1,))]
        >>> ring.total_derivative(ring.check(x * u0 * u1), 0).as_expr()
        _u_0*_u_1 + _u_0*_u_2*x + _u_1**2*x
        """
        result = p.ring.zero
        present = {k for monom in p.itermonoms() for k, e in enumerate(monom) if e}
        for k in sorted(present):
            v = self.variables[k]
            if v in self.jet:
                f, J = self.jet[v]
                K = tuple(j + (m == i) for m, j in enumerate(J))
                if (f, K) not in self.symbol:
                    raise _OrderBoundError
                result += p.diff(k) * self.gen[self.symbol[(f, K)]]
            elif v == self.independent[i]:
                result += p.diff(k)
        return self.primitive(result)

    def _compute_prolongation(self, p: Pol, steps: tuple[int, ...]) -> Pol:
        """D^steps p: steps[i] derivations by the i-th variable."""
        for i, k in enumerate(steps):
            for _ in range(k):
                p = self.total_derivative(p, i)
        return p

    def leaders(self, system: _System) -> dict[Symbol, _Jet]:
        """The leaders of the equations of the candidate simple system that
        are jets.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> ring = _DifferentialRing(["u"], [x], [], 1, "orderly")
        >>> u1 = ring.symbol[(0, (1,))]
        >>> list(ring.leaders(_System({u1: (ring.gen[u1], True)})).values())
        [(0, (1,))]
        """
        return {
            x: self.jet[x] for x, (_, is_eq) in system.triangular.items() if is_eq and x in self.jet
        }

    def multiplicative(self, system: _System) -> dict[Symbol, set[int]]:
        """The Janet-reductive derivations of the equations' leaders, the
        derivations taken from the last (as in the ranking and Example 3.1):
        i is reductive for u_J iff J_i is maximal among the leaders of u
        that agree with J after i.

        >>> from sympy import symbols
        >>> x, t = symbols("x t")
        >>> ring = _DifferentialRing(["u"], [x, t], [], 2, "orderly")
        >>> ut, uxx = ring.symbol[(0, (0, 1))], ring.symbol[(0, (2, 0))]
        >>> system = _System({ut: (ring.gen[ut], True), uxx: (ring.gen[uxx], True)})
        >>> sorted((str(v), sorted(d)) for v, d in ring.multiplicative(system).items())
        [('_u_0_1', [0, 1]), ('_u_2_0', [0])]
        """
        leaders = self.leaders(system)
        result = {}
        for x, (f, J) in leaders.items():
            same = [K for g, K in leaders.values() if g == f]
            result[x] = {
                i
                for i in range(len(J))
                if J[i] == max(K[i] for K in same if K[i + 1 :] == J[i + 1 :])
            }
        return result

    def reductor(self, system: _System, p: Pol) -> Pol | None:
        """The reductive prolongation of an equation whose leader is the
        leader of p (Algorithm 3.3), at the same jet only if its degree is
        not higher; algebraic for a parameter.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> ring = _DifferentialRing(["u"], [x], [], 3, "orderly")
        >>> u0, u1, u3 = (ring.symbol[(0, (k,))] for k in (0, 1, 3))
        >>> system = _System({u1: (ring.check(u1 - u0), True)})
        >>> ring.reductor(system, ring.gen[u3]).as_expr()
        -_u_2 + _u_3
        """
        x = self.ld(p)
        if x not in self.jet:
            return super().reductor(system, p)
        f, J = self.jet[x]
        multiplicative = self.multiplicative(system)
        for y, (g, K) in self.leaders(system).items():
            steps = tuple(j - k for j, k in zip(J, K, strict=True))
            if g != f or min(steps) < 0:
                continue
            if any(s > 0 and i not in multiplicative[y] for i, s in enumerate(steps)):
                continue
            q = system.triangular[y][0]
            if any(steps):
                return self.prolongation(q, steps)
            return q if self.mdeg(p, x) >= self.mdeg(q, x) else None
        return None

    def insert_equation(self, system: _System, x: Symbol, p: Pol) -> _System:
        """Algorithm 3.2: p into the candidate simple system; the entries
        whose leaders are derivatives of x back into the queue; the
        non-reductive prolongations not queued before into the queue.

        >>> from sympy import symbols
        >>> x, t = symbols("x t")
        >>> ring = _DifferentialRing(["u"], [x, t], [], 3, "orderly")
        >>> ut, uxx = ring.symbol[(0, (0, 1))], ring.symbol[(0, (2, 0))]
        >>> system = ring.insert_equation(_System(), ut, ring.gen[ut])
        >>> system = ring.insert_equation(system, uxx, ring.gen[uxx])
        >>> [p.as_expr() for p, _ in system.queue]
        [_u_2_1]
        >>> sorted(str(v) for v in system.triangular)
        ['_u_0_1', '_u_2_0']
        """
        system = system.with_entry(x, (p, True))
        if x in self.jet:
            f, J = self.jet[x]
            for y in list(system.triangular):
                if y == x or y not in self.jet:
                    continue
                g, K = self.jet[y]
                if g == f and all(k >= j for j, k in zip(J, K, strict=True)):
                    system = system.queued(system.triangular[y]).without_entry(y)
        prolonged = set(system.prolonged)
        new = []
        for y, reductive in self.multiplicative(system).items():
            q = system.triangular[y][0]
            for i in range(len(self.independent)):
                if i not in reductive and (q, i) not in prolonged:
                    prolonged.add((q, i))
                    steps = tuple(int(m == i) for m in range(len(self.independent)))
                    new.append((self.prolongation(q, steps), True))
        return replace(system.queued(*new), prolonged=frozenset(prolonged))


def differential_thomas_decomposition(
    equations: Iterable[Basic],
    inequations: Iterable[Basic] = (),
    functions: Sequence[Expr] = (),
    ranking: str | Sequence[Sequence[Expr]] = "orderly",
    factorize: bool = True,
    normal_form: bool = False,
) -> list[DifferentialSystem]:
    """A differential Thomas decomposition of equations = 0 and inequations
    != 0, polynomial in the functions, their derivatives and the parameters
    (Algorithm 3.6, DifferentialDecompose). The functions u(x, t), ... all
    depend on the same independent variables, which form the coefficient
    field; the remaining symbols are parameters (constants), ranked below
    every derivative and split on.

    ranking: "orderly" (by order, then the functions, the first listed
    highest), "elimination" (every derivative of a function listed
    earlier above those of the later ones) or blocks of the functions, the
    highest first, orderly within each (Lyakhov et al.: the transformation
    above the arbitrary functions of an equation). factorize and
    normal_form as in thomas_decomposition.

    The inviscid Burgers equation with solutions linear in x (Examples 3.1
    and 3.4): one simple system, u_xt is a consequence.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> u = Function("u")(x, t)
    >>> burgers = u.diff(t) + u * u.diff(x)
    >>> for s in differential_thomas_decomposition([burgers, u.diff(x, 2)], functions=[u]):
    ...     print(s)
    {Derivative(u(x, t), (x, 2)) = 0, u(x, t)*Derivative(u(x, t), x) + Derivative(u(x, t), t) = 0}

    A parameter splits: u' = a u, u'' = u.

    >>> u, a = Function("u")(x), symbols("a")
    >>> for s in differential_thomas_decomposition(
    ...     [u.diff(x) - a * u, u.diff(x, 2) - u], functions=[u]
    ... ):
    ...     print(s)
    {u(x) = 0, a**2 - 1 != 0}
    {-a*u(x) + Derivative(u(x), x) = 0, a - 1 = 0}
    {-a*u(x) + Derivative(u(x), x) = 0, a + 1 = 0}
    """
    equations, inequations, functions = list(equations), list(inequations), list(functions)
    if not functions:
        raise ValueError("no functions")
    independent: list[Symbol] = list(functions[0].args)
    if any(not isinstance(f, AppliedUndef) or list(f.args) != independent for f in functions):
        raise ValueError(f"{functions}: functions of the same independent variables expected")
    names = [f.func.__name__ for f in functions]
    blocks: str | list[int] = ranking if isinstance(ranking, str) else []
    if not isinstance(ranking, str):
        block = {f: i for i, b in enumerate(ranking) for f in b}
        if set(block) != set(functions):
            raise ValueError(f"{ranking}: the blocks must partition the functions")
        blocks = [block[f] for f in functions]
    expressions = [S(e) for e in (*equations, *inequations)]
    order = max((_order(e, functions) for e in expressions), default=0)
    parameters: list[Symbol] = sorted(
        set().union(*(e.free_symbols for e in expressions)) - set(independent), key=str
    )
    bound = order + _SLACK
    while True:
        ring = _DifferentialRing(names, independent, parameters, bound, blocks)
        try:
            start = _System().queued(
                *((ring.check(_jets(e, functions, ring)), True) for e in equations),
                *((ring.check(_jets(e, functions, ring)), False) for e in inequations),
            )
            systems = [s.normalized(ring, normal_form) for s in _decompose(start, ring, factorize)]
            break
        except _OrderBoundError:
            bound += 2
    systems.sort(key=lambda s: _system_key(s, ring))
    back = {s: _derivative(functions[f], J, independent) for (f, J), s in ring.symbol.items()}
    return [
        DifferentialSystem(
            [p.as_expr().xreplace(back) for p, is_eq in s if is_eq],
            [p.as_expr().xreplace(back) for p, is_eq in s if not is_eq],
        )
        for s in systems
    ]


def _order(e: Basic, functions: list[Expr]) -> int:
    """The highest order of a derivative of the functions in e.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> u = Function("u")(x)
    >>> _order(u.diff(x, 3) + u, [u])
    3
    """
    return max((d.derivative_count for d in e.atoms(Derivative) if d.expr in functions), default=0)


def _jets(e: Basic, functions: list[Expr], ring: _DifferentialRing) -> Expr:
    """e with the functions and their derivatives replaced by the jets.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> u = Function("u")(x)
    >>> _jets(u.diff(x) + x * u, [u], _DifferentialRing(["u"], [x], [], 1, "orderly"))
    _u_0*x + _u_1
    """
    independent = list(functions[0].args)
    jets = {}
    for d in S(e).atoms(Derivative):
        if d.expr in functions:
            J = tuple(dict(d.variable_count).get(x, 0) for x in independent)
            jets[d] = ring.symbol[(functions.index(d.expr), J)]
    e = S(e).xreplace(jets)
    zero = (0,) * len(independent)
    return e.xreplace({f: ring.symbol[(i, zero)] for i, f in enumerate(functions)})


def _derivative(u: Expr, J: tuple[int, ...], independent: list[Symbol]) -> Expr:
    """The derivative of u with multi-index J.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> _derivative(Function("u")(x, t), (1, 2), [x, t])
    Derivative(u(x, t), (t, 2), x)
    >>> _derivative(Function("u")(x, t), (1, 1), [x, t]) == Function("u")(x, t).diff(t, x)
    True
    """
    pairs = [(x, k) for x, k in zip(independent, J, strict=True) if k]
    return u.diff(*pairs) if pairs else u  # diff: the canonical order of the variables
