"""Ordinary linear differential operators L = a_n D^n + ... + a_1 D + a_0, D =
d/dx, with coefficients rational in x (and parameters) (#23): Schwarz,
Algorithmic Lie Theory for Solving Ordinary Differential Equations, chapter 2.

* LinearOperator: sum, product (composition: (L M)(y) = L(M(y))), application
  to a function, the ODE L(y) = 0 and back (from_ode)
* right division L = Q M + R (divmod_right), greatest common right divisor
  (gcrd: its solutions are those common to L and M) and least common left
  multiple (lclm: the smallest operator with the solutions of both), by the
  Euclidean algorithm (Schwarz, Algorithms 2.9 and 2.10 for m = n = 1)
* rational_solutions: a basis of the rational solutions (Algorithm 2.1): the
  poles among the zeros of the leading coefficient, their orders and the
  degree from the indicial equations there and at infinity, then a linear
  system for the coefficients
* right_factors: the right factors D - w with w rational (Algorithm 2.2: w
  solves the Riccati equation of L), for any order: at every pole and at
  infinity the possible principal parts of w (Newton polygon) and exponents
  (indicial equation) of a solution y = exp(int w dx); for each combination
  w0 of them the polynomial solutions u of the equation of y = exp(int w0 dx) u,
  w = w0 + u'/u
* loewy: the Loewy decomposition for the orders 1 to 3 (Schwarz, Loewy
  Decomposition of Linear Differential Equations, 2012, chapter 2): L is the
  product of its Loewy components, each the lclm of irreducible operators,
  the rightmost one of all irreducible right factors. Those of order 2 of an
  operator of order 3 come from the first-order right factors of the adjoint

The coefficients are kept as cancelled rational functions.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from itertools import product
from math import prod
from typing import Any

from sympy import (
    Derivative,
    Dummy,
    Expr,
    Mul,
    Poly,
    Pow,
    S,
    Symbol,
    binomial,
    cancel,
    default_sort_key,
    diff,
    expand,
    factor_list,
    ff,
    gcd_list,
    lcm,
    linsolve,
    roots,
    simplify,
    sympify,
    together,
)
from sympy.polys.polyerrors import PolynomialError

__all__ = ["LinearOperator"]


def _tidy(coefficients: Sequence[Any]) -> tuple[Expr, ...]:
    """The coefficients cancelled, without vanishing leading ones (at least one)."""
    result = [cancel(sympify(c)) for c in coefficients]
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return tuple(result) if result else (S.Zero,)


@dataclass(frozen=True)
class LinearOperator:
    """L = coefficients[0] + coefficients[1] D + ... + coefficients[n] D^n
    in the variable x.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> L = LinearOperator((-1, 1), x)  # D - 1
    >>> L * L
    LinearOperator(coefficients=(1, -2, 1), x=x)
    >>> LinearOperator((0, x), x) * LinearOperator((0, 1), x)  # x D o D = x D^2
    LinearOperator(coefficients=(0, 0, x), x=x)
    >>> LinearOperator((0, 1), x) * LinearOperator((0, x), x)  # D o x D = x D^2 + D
    LinearOperator(coefficients=(0, 1, x), x=x)
    """

    coefficients: tuple[Any, ...]  # Expr after __post_init__
    x: Symbol

    def __post_init__(self) -> None:
        object.__setattr__(self, "coefficients", _tidy(self.coefficients))

    @classmethod
    def from_ode(cls, ode: Expr, y: Expr) -> LinearOperator:
        """The operator of a linear homogeneous ODE in y(x) (ode = 0).
        ValueError if it is not linear and homogeneous in y.

        >>> from sympy import Function, symbols
        >>> x = symbols("x")
        >>> y = Function("y")(x)
        >>> LinearOperator.from_ode(x * y.diff(x, 2) - y, y)
        LinearOperator(coefficients=(-1, 0, x), x=x)
        """
        x = y.args[0]
        e = expand(sympify(ode))
        derivatives = [d for d in e.atoms(Derivative) if d.expr == y]
        n = max((d.derivative_count for d in derivatives), default=0)
        terms = [y] + [Derivative(y, (x, k)) for k in range(1, n + 1)]
        coefficients = [e.coeff(t) for t in terms]
        rest = expand(e - sum(c * t for c, t in zip(coefficients, terms, strict=True)))
        if rest != 0 or any(c.has(y) for c in coefficients):
            raise ValueError(f"{ode} is not linear and homogeneous in {y}")
        return cls(tuple(coefficients), x)

    @property
    def order(self) -> int:
        """The order (0 for the zero operator)."""
        return len(self.coefficients) - 1

    def is_zero(self) -> bool:
        """Whether this is the zero operator."""
        return self.coefficients == (S.Zero,)

    def monic(self) -> LinearOperator:
        """The operator divided by its leading coefficient.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> LinearOperator((1, x), x).monic()
        LinearOperator(coefficients=(1/x, 1), x=x)
        """
        lead = self.coefficients[-1]
        return LinearOperator(tuple(c / lead for c in self.coefficients), self.x)

    def __call__(self, f: Any) -> Expr:
        """L applied to f(x).

        >>> from sympy import exp, symbols
        >>> x = symbols("x")
        >>> LinearOperator((-2, 1), x)(exp(2 * x))
        0
        """
        f = sympify(f)
        return cancel(sum(c * diff(f, self.x, k) for k, c in enumerate(self.coefficients)))

    def ode(self, y: Expr) -> Expr:
        """L(y) as an expression in y(x) and its derivatives."""
        return sum(
            (
                c * (y if k == 0 else Derivative(y, (self.x, k)))
                for k, c in enumerate(self.coefficients)
            ),
            S.Zero,
        )

    def _same_variable(self, other: LinearOperator) -> None:
        if other.x != self.x:
            raise ValueError(f"operators in {self.x} and {other.x}")

    def __add__(self, other: LinearOperator) -> LinearOperator:
        self._same_variable(other)
        n = max(len(self.coefficients), len(other.coefficients))
        a = self.coefficients + (S.Zero,) * (n - len(self.coefficients))
        b = other.coefficients + (S.Zero,) * (n - len(other.coefficients))
        return LinearOperator(tuple(p + q for p, q in zip(a, b, strict=True)), self.x)

    def __neg__(self) -> LinearOperator:
        return LinearOperator(tuple(-c for c in self.coefficients), self.x)

    def __sub__(self, other: LinearOperator) -> LinearOperator:
        return self + (-other)

    def __mul__(self, other: LinearOperator | Any) -> LinearOperator:
        """The composition L o M, or L times a function on the left (f L)."""
        if not isinstance(other, LinearOperator):
            return LinearOperator(tuple(sympify(other) * c for c in self.coefficients), self.x)
        self._same_variable(other)
        result: list[Expr] = [S.Zero] * (self.order + other.order + 1)
        # D^k o (b D^m) = sum_j binomial(k, j) b^(j) D^(k - j + m)
        for k, a in enumerate(self.coefficients):
            if a == 0:
                continue
            for m, b in enumerate(other.coefficients):
                for j in range(k + 1):
                    result[k - j + m] += a * binomial(k, j) * diff(b, self.x, j)
        return LinearOperator(tuple(result), self.x)

    def __rmul__(self, other: Any) -> LinearOperator:
        return self * other

    def divmod_right(self, other: LinearOperator) -> tuple[LinearOperator, LinearOperator]:
        """Q and R with self = Q other + R, order R < order other.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> D = LinearOperator((0, 1), x)
        >>> L = LinearOperator((2, -3, 1), x)  # (D - 1)(D - 2)
        >>> L.divmod_right(LinearOperator((-2, 1), x))
        (LinearOperator(coefficients=(-1, 1), x=x), LinearOperator(coefficients=(0,), x=x))
        """
        self._same_variable(other)
        if other.is_zero():
            raise ZeroDivisionError("right division by the zero operator")
        quotient = LinearOperator((0,), self.x)
        remainder = self
        while not remainder.is_zero() and remainder.order >= other.order:
            k, before = remainder.order - other.order, remainder.order
            term = LinearOperator(
                (0,) * k + (remainder.coefficients[-1] / other.coefficients[-1],), self.x
            )
            quotient += term
            remainder = remainder - term * other
            if not remainder.is_zero() and remainder.order >= before:
                # the leading coefficient did not cancel (not expected after cancel)
                raise ArithmeticError(f"no progress in the right division by {other}")
        return quotient, remainder

    def gcrd(self, other: LinearOperator) -> LinearOperator:
        """The monic greatest common right divisor: the operator whose solutions
        are the common solutions.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> L = LinearOperator((2, -3, 1), x)  # solutions exp(x), exp(2 x)
        >>> M = LinearOperator((3, -4, 1), x)  # solutions exp(x), exp(3 x)
        >>> L.gcrd(M)
        LinearOperator(coefficients=(-1, 1), x=x)
        """
        a, b = self, other
        while not b.is_zero():
            a, b = b, a.divmod_right(b)[1]
        return a.monic()

    def lclm(self, other: LinearOperator) -> LinearOperator:
        """The monic least common left multiple: the operator of least order
        whose solutions include those of both (U self = V other), by the
        extended Euclidean algorithm.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> LinearOperator((-1, 1), x).lclm(LinearOperator((-2, 1), x))
        LinearOperator(coefficients=(2, -3, 1), x=x)
        >>> LinearOperator((0, x), x).lclm(LinearOperator((-1, x), x))  # 1 and x
        LinearOperator(coefficients=(0, 0, 1), x=x)
        """
        self._same_variable(other)
        one, zero = LinearOperator((1,), self.x), LinearOperator((0,), self.x)
        # r0 = s0 self + t0 other, r1 = s1 self + t1 other
        r0, s0 = self, one
        r1, s1 = other, zero
        while not r1.is_zero():
            q, r = r0.divmod_right(r1)
            r0, r1 = r1, r
            s0, s1 = s1, s0 - q * s1
        # s1 self + t1 other = 0: s1 self is the lclm
        return (s1 * self).monic()

    def polynomial_coefficients(self) -> tuple[Expr, ...]:
        """The coefficients times the least common multiple of their
        denominators: polynomials in x."""
        fractions = [together(c).as_numer_denom() for c in self.coefficients]
        denominators = [d for _, d in fractions]
        common = lcm(denominators) if len(denominators) > 1 else denominators[0]
        result = tuple(cancel(c * common) for c in self.coefficients)
        if all(c.is_polynomial(self.x) for c in result):
            return result
        # radicals hide common factors: the product of the denominators
        return tuple(
            expand(n * Mul(*(d for j, d in enumerate(denominators) if j != k)))
            for k, (n, _) in enumerate(fractions)
        )

    def rational_solutions(self) -> list[Expr]:
        """A basis of the rational solutions of L(y) = 0 (Schwarz, Algorithm
        2.1); poles only where the leading coefficient vanishes, at roots
        SymPy finds.

        Kamke 2.201 (Schwarz, Example 2.1):

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> LinearOperator((-4 / x**2, 2 + 1 / x, 1), x).rational_solutions()
        [(2*x**2 - 4*x + 3)/(2*x**2)]
        >>> LinearOperator((0, 0, 1), x).rational_solutions()
        [1, x]
        """
        x = self.x
        a = [Poly(c, x) for c in self.polynomial_coefficients()]
        m = Dummy("m")
        poles = {}
        for p in roots(a[-1]):
            bound = _pole_order(a, x, p, m)
            if bound > 0:
                poles[p] = bound
        degree = _degree_bound(a, m) + sum(poles.values())
        if degree < 0:
            return []
        return _solutions_over(self, Mul(*[(x - p) ** k for p, k in poles.items()]), degree)

    def twisted(self, w: Any) -> LinearOperator:
        """The operator of u in y = exp(int w dx) u: D replaced by D + w.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> LinearOperator((1, -2, 1), x).twisted(1)  # y'' - 2 y' + y = 0, y = exp(x) u
        LinearOperator(coefficients=(0, 0, 1), x=x)
        """
        return _substituted(self.coefficients, LinearOperator((w, 1), self.x))

    def right_factors(self, limit: int = 4096) -> list[LinearOperator]:
        """The first-order right factors D - w of L, w rational in x: L =
        Q (D - w), y = exp(int w dx) a solution of L(y) = 0 (Schwarz,
        Algorithm 2.2), for linearly independent solutions y. If the quotient
        of some of these y is rational, their linear combinations give
        further factors: D and D - 1/x (y = 1, x) for D^2, whose factors are
        D - c/(c x + 1) and D - 1/x.

        Parameters are generic. Constants (poles, principal parts, exponents)
        are roots of polynomials whose irreducible factors are quadratic or
        c**n = r; factors with other constants are not found (D**3 + D + 1
        has none here), except for poles at all roots of an irreducible q of
        higher degree, with the same exponent e: e q'/q in w.
        NotImplementedError for more than limit combinations of the local parts.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> for factor in LinearOperator((-1, 0, 1), x).right_factors():  # exp(-x), exp(x)
        ...     print(factor.coefficients)
        (-1, 1)
        (1, 1)
        >>> LinearOperator((-x, 0, 1), x).right_factors()  # Airy
        []
        """
        x = self.x
        if self.is_zero():
            raise ValueError("right factors of the zero operator")
        if self.order == 0:
            return []
        # (w, e): y = exp(int w dx) of exponent e, for each singular point
        local = [_at_infinity(self)]
        for q in _irreducible_factors(self.polynomial_coefficients()[-1], x):
            local += _at_roots(self, q)
        if (count := prod(len(parts) for parts in local)) > limit:
            raise NotImplementedError(f"{count} combinations of local solutions (limit {limit})")
        factors = []
        for combination in product(*local):
            # u = x**N + ..., N = - (sum of all exponents)
            if not _maybe_natural(-sum(e for _, e in combination)):
                continue
            w0 = sum((w for w, _ in combination), S.Zero)
            reduced = self.twisted(w0)
            a = [Poly(c, x) for c in reduced.polynomial_coefficients()]
            for u in _solutions_over(reduced, S.One, _degree_bound(a, Dummy("m"))):
                factors.append(LinearOperator((-(w0 + diff(u, x) / u), 1), x))
        for factor in factors:
            if not _is_zero(self.divmod_right(factor)[1]):
                raise ArithmeticError(f"{factor} does not divide {self}")
        return sorted(factors, key=lambda f: str(f.coefficients))

    def adjoint(self) -> LinearOperator:
        """The adjoint, sum of (-D)^k a_k: (L M)* = M* L*, L** = L.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> LinearOperator((0, x), x).adjoint()  # -D x = -x D - 1
        LinearOperator(coefficients=(-1, -x), x=x)
        """
        result = LinearOperator((0,), self.x)
        power = LinearOperator((1,), self.x)
        for a in self.coefficients:
            result += power * LinearOperator((a,), self.x)
            power = LinearOperator((0, -1), self.x) * power
        return result

    def loewy(self) -> list[list[LinearOperator]]:
        """The Loewy decomposition of an operator of order 1, 2 or 3: lists
        F_1, ..., F_m of monic irreducible operators with L = a_n lclm(F_1)
        ... lclm(F_m), F_m for all irreducible right factors of L, F_(m-1)
        for those of the quotient, and so on.

        Irreducible as far as right_factors finds the factors: see its
        limits on constants. NotImplementedError for higher orders.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> for factors in LinearOperator((-1, 2 - x, 1), x).loewy():
        ...     print([f.coefficients for f in factors])
        [(0, 1)]
        [(2 - x, 1)]
        """
        if not 1 <= self.order <= 3:
            raise NotImplementedError(f"Loewy decomposition for order {self.order}")
        components: list[list[LinearOperator]] = []
        rest = self.monic()
        while rest.order > 0:
            factors = rest.right_factors() + rest.second_order_right_factors() or [rest]
            components.insert(0, factors)
            component = factors[0]
            for f in factors[1:]:
                component = component.lclm(f)
            rest = rest.divmod_right(component)[0]
        return components

    def second_order_right_factors(self) -> list[LinearOperator]:
        """The irreducible right factor of order 2 of an operator of order 3,
        [] if there is none (or for other orders): L = (D - v) M, D + v a
        right factor of the adjoint. There is at most one: two of them have a
        common solution, and so a common right factor of order 1.

        >>> from sympy import symbols
        >>> x = symbols("x")
        >>> airy = LinearOperator((-x, 0, 1), x)
        >>> (LinearOperator((1, 1), x) * airy).second_order_right_factors() == [airy]
        True
        """
        if self.order != 3:
            return []
        L = self.monic()
        for f in L.adjoint().right_factors():
            left = LinearOperator((-f.coefficients[0], 1), self.x)  # D + w for f = D - w
            M = L.adjoint().divmod_right(f)[0].adjoint().monic()
            if not M.right_factors() and _is_zero(left * M - L):
                return [M]
        return []


def _is_zero(L: LinearOperator) -> bool:
    """Whether L = 0, with radicals in the coefficients simplified."""
    return all(simplify(c) == 0 for c in L.coefficients)


def _substituted(coefficients: Sequence[Expr], M: LinearOperator) -> LinearOperator:
    """sum of coefficients[k] M^k."""
    result, power = LinearOperator((0,), M.x), LinearOperator((1,), M.x)
    for k, c in enumerate(coefficients):
        if k:
            power = M * power
        result += c * power
    return result


def _solutions_over(L: LinearOperator, denominator: Expr, degree: int) -> list[Expr]:
    """A basis of the solutions P/denominator, P a polynomial of at most this degree."""
    if degree < 0:
        return []
    x = L.x
    cs = [Dummy(f"c{k}") for k in range(degree + 1)]
    candidate = sum((c * x**k for k, c in enumerate(cs)), S.Zero) / denominator
    residual = Poly(
        expand(together(L(candidate) * denominator ** (L.order + 1))).as_numer_denom()[0], x
    )
    solution = linsolve(residual.coeffs(), cs)
    if not solution:
        return []
    general = next(iter(solution))
    free = sorted(set().union(*(e.free_symbols for e in general)) & set(cs), key=cs.index)
    basis = []
    for f in free:
        values = {g: (1 if g == f else 0) for g in free}
        numerator = sum((e.subs(values) * x**k for k, e in enumerate(general)), S.Zero)
        basis.append(cancel(numerator / denominator))
    return basis


def _lowest_terms(L: LinearOperator) -> dict[int, tuple[int, Expr]]:
    """k: (v, c) with a_k = c x**v + higher powers, for the a_k != 0 (up to a
    common factor of the coefficients)."""
    result = {}
    for k, a in enumerate(L.polynomial_coefficients()):
        for (v,), c in reversed(Poly(a, L.x).terms()):
            if c != 0 and (c.is_Rational or simplify(c) != 0):  # radicals may hide a zero
                result[k] = (v, c)
                break
    return result


def _local_solutions(L: LinearOperator, below: int | None = None) -> list[tuple[Expr, Expr]]:
    """The (w, e) of the formal solutions exp(int w dx) x**e (1 + ...) at x =
    0, w a sum of c/x**r with integers 1 < r (< below); of the e that differ
    by integers only the least.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _local_solutions(LinearOperator((-2, 0, x**2), x))  # 1/x, x**2
    [(0, -1)]
    >>> _local_solutions(LinearOperator((-1, x**2), x))  # exp(-1/x)
    [(x**(-2), 0)]
    """
    x, lowest = L.x, _lowest_terms(L)
    m = Dummy("m")
    least = min(v - k for k, (v, _) in lowest.items())
    indicial = sum((c * ff(m, k) for k, (v, c) in lowest.items() if v - k == least), S.Zero)
    result = [(S.Zero, e) for e in _least(_constants(indicial, m))]
    # w = c/x**r + ...: at least two of the terms a_k w**k are of lowest order
    slopes = {
        (vk - vj) // (k - j)
        for k, (vk, _) in lowest.items()
        for j, (vj, _) in lowest.items()
        if j < k and (vk - vj) % (k - j) == 0
    }
    for r in sorted(slopes):
        if r < 2 or (below is not None and r >= below):
            continue
        least = min(v - r * k for k, (v, _) in lowest.items())
        edge = sum((c * m**k for k, (v, c) in lowest.items() if v - r * k == least), S.Zero)
        for c in _constants(edge, m):
            if c != 0:
                w = c / x**r
                result += [(w + rest, e) for rest, e in _local_solutions(L.twisted(w), r)]
    return result


def _at_infinity(L: LinearOperator) -> list[tuple[Expr, Expr]]:
    """The polynomial parts w at infinity and the exponents e in 1/x of the
    solutions exp(int w dx) x**(-e) (1 + ...).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _at_infinity(LinearOperator((-1 - x**2, 0, 1), x))  # x exp(-x**2/2)..., exp(x**2/2)
    [(-x, 1), (x, 0)]
    """
    x, t = L.x, Dummy("t")
    # x = 1/t: d/dx = -t**2 d/dt, w dx = -w/t**2 dt
    inverted = _substituted(
        [c.subs(x, 1 / t) for c in L.coefficients], LinearOperator((0, -(t**2)), t)
    )
    return [(cancel(-(t**2) * w).subs(t, 1 / x), e) for w, e in _local_solutions(inverted)]


def _at_roots(L: LinearOperator, q: Expr) -> list[list[tuple[Expr, Expr]]]:
    """The parts w of y'/y with poles at the roots of the irreducible q, and
    the exponents: a list for each root, or one for all roots together
    (_conjugate; e then the sum of the exponents)."""
    x, t = L.x, Dummy("t")
    poles = _radical_roots(q, x)
    if len(poles) != 1:
        exponents, complete = _conjugate(L, q)
        if complete or not poles:
            return [[(e * q.diff(x) / q, e * Poly(q, x).degree()) for e in exponents]]
    result = []
    for p in poles:
        shifted = LinearOperator(tuple(c.subs(x, p + t) for c in L.coefficients), t)
        result.append([(w.subs(t, x - p) + e / (x - p), e) for w, e in _local_solutions(shifted)])
    return result


def _least(exponents: Sequence[Expr]) -> list[Expr]:
    """Of the exponents that differ by integers only the least."""
    result: list[Expr] = []
    for e in exponents:
        for i, other in enumerate(result):
            difference = cancel(e - other)
            if difference.is_integer:
                if difference < 0:
                    result[i] = e
                break
        else:
            result.append(e)
    return result


def _conjugate(L: LinearOperator, q: Expr) -> tuple[list[Expr], bool]:
    """The exponents (_least) common to all roots of the irreducible q, for
    solutions q**e (1 + ...): a_k = q**v b, at a root p b(p) q'(p)**v is the
    lowest coefficient; the indicial equation holds modulo q. And whether
    these are the only local solutions at each root (all exponents there are
    known and differ by integers).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> q = x**3 + x + 1
    >>> _conjugate(LinearOperator((-2 * q.diff(x), q), x), q)
    ([2], True)
    """
    x, m = L.x, Dummy("m")
    modulus = Poly(q, x)
    lowest = {}
    for k, c in enumerate(L.polynomial_coefficients()):
        if c == 0:
            continue
        b, v = Poly(c, x), 0
        while (division := b.div(modulus))[1].is_zero:
            b, v = division[0], v + 1
        lowest[k] = (v, b * modulus.diff(x) ** v)
    least = min(v - k for k, (v, _) in lowest.items())
    indicial = sum(
        (b.as_expr() * ff(m, k) for k, (v, b) in lowest.items() if v - k == least), S.Zero
    )
    conditions = Poly(expand(indicial), x).rem(modulus).coeffs()
    common = Poly(gcd_list(conditions), m)
    exponents = _least(_constants(common.as_expr(), m))
    return exponents, len(exponents) == 1 and common.degree() == L.order and all(
        _radical_roots(f, m) for f in _irreducible_factors(common.as_expr(), m)
    )


def _irreducible_factors(polynomial: Expr, m: Symbol) -> list[Expr]:
    """The different irreducible factors in m, over the numeric radicals of
    the coefficients; unfactored where SymPy does not factor.

    >>> from sympy import symbols
    >>> m = symbols("m")
    >>> _irreducible_factors((m - 1) ** 2 * (m**2 - 2), m)
    [m - 1, m**2 - 2]
    """
    e = expand(polynomial)
    radicals = any(p.exp.is_Rational and not p.exp.is_Integer for p in e.atoms(Pow))
    try:
        factors = factor_list(e, m, extension=True) if radicals else factor_list(e, m)
    except (PolynomialError, NotImplementedError):  # parameters under the root
        factors = (S.One, [(e, 1)])
    return [f for f, _ in factors[1] if f.has(m)]


def _radical_roots(q: Expr, m: Symbol) -> list[Expr]:
    """The roots of the irreducible q in m, without the formulas for cubics
    and quartics ([] for m**3 + m + 1: they make the coefficients too large)."""
    found = roots(Poly(q, m), cubics=False, quartics=False, quintics=False)
    return sorted(found, key=default_sort_key)


def _constants(polynomial: Expr, m: Symbol) -> list[Expr]:
    """The roots in m of the irreducible factors by _radical_roots.

    >>> from sympy import symbols
    >>> m = symbols("m")
    >>> _constants((m - 1) ** 2 * (m**2 - 2) * (m**3 + m + 1), m)
    [1, -sqrt(2), sqrt(2)]
    """
    return [r for q in _irreducible_factors(polynomial, m) for r in _radical_roots(q, m)]


def _maybe_natural(e: Expr) -> bool:
    """Whether e can be 0, 1, 2, ...: numbers with radicals are only checked
    numerically."""
    e = cancel(e)
    if e.free_symbols:
        e = simplify(e)
    if e.free_symbols:
        return False
    if e.is_Rational:
        return bool(e.is_integer and e >= 0)
    value = complex(e.evalf(30))
    return abs(value - round(value.real)) < 1e-12 and round(value.real) >= 0


def _integer_roots(polynomial: Expr, m: Symbol) -> list[int]:
    """The integer roots of a polynomial in m (with numeric coefficients only
    those that are integers)."""
    if polynomial == 0:
        return []
    return [int(r) for r in roots(Poly(polynomial, m)) if r.is_integer]


def _pole_order(a: list[Poly], x: Symbol, p: Expr, m: Symbol) -> int:
    """The largest order M of a pole at x = p that a solution (x - p)**(-M) ...
    can have: the negative integer roots of the indicial equation there."""
    t = Dummy("t")
    # the coefficients around p: a_k(p + t) = t**v_k (c_k + ...)
    shifted = [Poly(c.as_expr().subs(x, p + t), t) for c in a]
    lowest = [(min(mon[0] for mon in s.monoms()) if not s.is_zero else None) for s in shifted]
    orders = [v - k for k, v in enumerate(lowest) if v is not None]
    least = min(orders)
    indicial = sum(
        (
            s.coeff_monomial(t**v) * ff(m, k)
            for k, (s, v) in enumerate(zip(shifted, lowest, strict=True))
            if v is not None and v - k == least
        ),
        S.Zero,
    )
    negative = [-r for r in _integer_roots(indicial, m) if r < 0]
    return max(negative, default=0)


def _degree_bound(a: list[Poly], m: Symbol) -> int:
    """The largest degree N of a polynomial part x**N + ...: the nonnegative
    integer roots of the indicial equation at infinity (-1 if none)."""
    degrees = [(c.degree() if not c.is_zero else None) for c in a]
    orders = [d - k for k, d in enumerate(degrees) if d is not None]
    greatest = max(orders)
    indicial = sum(
        (
            c.LC() * ff(m, k)
            for k, (c, d) in enumerate(zip(a, degrees, strict=True))
            if d is not None and d - k == greatest
        ),
        S.Zero,
    )
    return max((r for r in _integer_roots(indicial, m) if r >= 0), default=-1)
