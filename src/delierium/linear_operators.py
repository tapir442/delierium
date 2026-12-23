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

The coefficients are kept as cancelled rational functions.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from sympy import (
    Derivative,
    Dummy,
    Expr,
    Mul,
    Poly,
    S,
    Symbol,
    binomial,
    cancel,
    diff,
    expand,
    ff,
    lcm,
    linsolve,
    roots,
    sympify,
    together,
)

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
        denominators = [together(c).as_numer_denom()[1] for c in self.coefficients]
        common = lcm(denominators) if len(denominators) > 1 else denominators[0]
        return tuple(cancel(c * common) for c in self.coefficients)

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
        cs = [Dummy(f"c{k}") for k in range(degree + 1)]
        denominator = Mul(*[(x - p) ** k for p, k in poles.items()])
        candidate = sum((c * x**k for k, c in enumerate(cs)), S.Zero) / denominator
        residual = Poly(
            expand(together(self(candidate) * denominator ** (self.order + 1))).as_numer_denom()[0],
            x,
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
