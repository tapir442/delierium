"""Linear ODEs with a function K in the coefficients (handbook 2.1.9, 3.1.9,
4.1.6: K = f(x) arbitrary; also sin(x)**n, log(x)**n, x**n, ...): the operator
split by the powers of K. Solutions free of K are those of the greatest common
right divisor M of the parts, L = Q M (kernel_factor); a left factor Q free of
K is one of the adjoint (kernel_left_factor); for order 2 a solution w = y'/y
free of K is read off (kernel_particular). circular_solutions: sinh, cosh, sin,
cos for coefficients with such functions. Used by ode_classes."""

import cmath
import random
from cmath import isfinite
from collections.abc import Iterator, Sequence

from mpmath import matrix, polyroots, polyval, workdps
from mpmath.libmp import NoConvergence
from sympy import (
    Add,
    Basic,
    Derivative,
    Dummy,
    Expr,
    Integer,
    Mul,
    Pow,
    Rational,
    S,
    Symbol,
    binomial,
    cancel,
    cos,
    cosh,
    cot,
    coth,
    exp,
    expand,
    lcm,
    log,
    simplify,
    sin,
    sinh,
    tan,
    tanh,
    together,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import (
    InverseTrigonometricFunction,
    TrigonometricFunction,
)

from delierium.helpers import numeric_value, numerically_zero


def _vanishes(terms: Sequence[Expr]) -> bool:
    """sum(terms) == 0 at four random points (positive values near 1),
    relative to the size of the terms; an arbitrary function f(u) replaced
    by p + q exp(r u), p, q, r random. Exact tests (cancel) may not end on
    the coefficients of the handbook.

    >>> from sympy import Function, symbols
    >>> t = symbols("t")
    >>> f = Function("f")(t)
    >>> _vanishes([(t + 1) ** 2, -(t**2) - 2 * t - 1]), _vanishes([t, S.One])
    (True, False)
    >>> _vanishes([f.diff(t) * f, -(f**2).diff(t) / 2]), _vanishes([f, -f.diff(t)])
    (True, False)
    """
    return all(
        len(values) == len(terms) and numerically_zero(sum(values, 0j), sum(abs(v) for v in values))
        for values in _at_points(terms)
    )


def not_linear(rhs: Expr, w: Sequence[Symbol]) -> bool:
    """Whether rhs is certainly not linear (with a constant) in w: B(p + u + v) -
    B(p + u) - B(p + v) + B(p) is not 0 at random points. False if it has no
    values there.

    >>> from sympy import Function, symbols
    >>> x, a, b = symbols("x a b")
    >>> f = Function("f")
    >>> [not_linear(e, [a, b]) for e in (f(x) * a + b, (a**2 - b**2) / (a + b), a * b, f(a))]
    [False, False, True, True]
    """
    rng = random.Random(3)
    p, u, v = ([Rational(rng.randint(31, 169), 100) for _ in w] for _ in range(3))

    def moved(*steps: Sequence[Expr]) -> Expr:
        return rhs.subs(
            {s: sum(c, S.Zero) for s, c in zip(w, zip(*steps, strict=True), strict=True)}
        )

    terms = [moved(p, u, v), -moved(p, u), -moved(p, v), moved(p)]
    return any(
        len(values) == len(terms)
        and all(map(cmath.isfinite, values))
        and not numerically_zero(sum(values, 0j), sum(abs(c) for c in values))
        for values in _at_points(terms)
    )


def _at_points(terms: Sequence[Expr]) -> Iterator[list[complex]]:
    """The values of the terms at four random points, without those that have
    none, see _vanishes.

    >>> list(_at_points([S.One, S(2)]))[0]
    [(1+0j), (2+0j)]
    """
    rng = random.Random(1)

    def number() -> Rational:
        # near 1, not 1 (log(1) = 0): exp(lam x**2) at 9.7 has 400 digits,
        # and evalf loses the difference
        return Rational(rng.choice([k for k in range(31, 170) if k != 100]), 100)

    def concrete(f: AppliedUndef) -> Expr:
        return number() + number() * exp(number() * Add(*f.args))

    functions = set().union(*(e.atoms(AppliedUndef) for e in terms))
    if functions:
        replacement = {f: concrete(f) for f in sorted(functions, key=str)}
        terms = [e.subs(replacement).doit() for e in terms]
    variables = sorted(set().union(*(e.free_symbols for e in terms)), key=str)
    for _ in range(4):
        point = {v: number() for v in variables}
        yield [v for e in terms if (v := numeric_value(e, point)) is not None]


def _normal(c: Expr, x: Symbol) -> Expr:
    """cancel for a function rational in x and in functions like x**n, exp(l
    x), f(x), simplify (slow with several parameters, PZ 3.1.2.118) for others.

    >>> from sympy import Function, symbols
    >>> x, n = symbols("x n")
    >>> f = Function("f")(x)
    >>> _normal((x ** (2 * n) - f**2) / (x**n + f), x)
    x**n - f(x)
    """
    names: dict[Expr, Dummy] = {}

    def powers(p: Expr) -> Expr:
        # x**(2 n + 1) = X**2 x with X = x**n
        result = S.One
        base, exponent = p.as_base_exp()
        for part in Add.make_args(expand(exponent)):
            degree, rest = part.as_coeff_Mul()
            kernel = base**rest
            if not kernel.is_rational_function(x):
                kernel = names.setdefault(kernel, Dummy(f"X{len(names)}"))
            result *= kernel**degree
        return result

    symbolic = {
        p: powers(p) for p in c.atoms(Pow, exp) if p.has(x) and not p.as_base_exp()[1].is_number
    }
    e = c.xreplace(symbolic)
    unknown = {
        f for f in e.atoms(AppliedUndef, Derivative, log, InverseTrigonometricFunction) if f.has(x)
    }
    e = e.xreplace({f: names.setdefault(f, Dummy(f"X{len(names)}")) for f in unknown})
    if not e.is_rational_function(x, *names.values()):
        return _one_quotient(simplify(c), c)
    return cancel(e).xreplace({name: kernel for kernel, name in names.items()})


def _one_quotient(e: Expr, original: Expr) -> Expr:
    """e with coth and cot as in the original, where simplify writes 1/tanh
    and 1/tan in a part of it: coth(x)**n and (1/tanh(x))**n are one function
    (PZ 3.1.8.81).

    >>> from sympy import symbols
    >>> x, n = symbols("x n")
    >>> _one_quotient(coth(x) ** n + (1 / tanh(x)) ** n, coth(x) ** n)
    2*coth(x)**n
    """
    for f, inverse in ((tanh, coth), (tan, cot)):
        if original.has(inverse) and not original.has(f):
            e = e.replace(f, lambda u, g=inverse: 1 / g(u))
    return e


def _divided(a: Sequence[Expr], b: Sequence[Expr], x: Symbol) -> tuple[list[Expr], list[Expr]]:
    """Quotient and remainder of the right division of sum a_k D^k by the monic
    sum b_k D^k; coefficients that vanish numerically (_vanishes) are 0: cancel
    does not see it for tanh(x)**n.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _divided([S(2), S(-3), S.One], [S(-2), S.One], x)  # (D - 1)(D - 2)
    ([-1, 1], [])
    """
    m = len(b) - 1
    rest = list(a)
    quotient = [S.Zero] * max(len(a) - m, 0)
    t = Dummy("x", positive=True)
    while len(rest) > m:
        k, lead = len(rest) - 1 - m, rest[-1]
        quotient[k] = lead
        # D^k o (b_i D^i) = sum_j binomial(k, j) b_i^(j) D^(k - j + i)
        for i, c in enumerate(b):
            for j in range(k + 1):
                rest[k - j + i] -= lead * binomial(k, j) * c.diff(x, j)
        rest = _trimmed([_normal(c, x) for c in rest[:-1]], x, t)
    return quotient, rest


def _trimmed(a: Sequence[Expr], x: Symbol, t: Symbol) -> list[Expr]:
    """a with the coefficients that vanish numerically as 0, without those at
    the end."""
    result = [S.Zero if c == 0 or _vanishes(Add.make_args(expand(c.subs(x, t)))) else c for c in a]
    while result and result[-1] == 0:
        result.pop()
    return result


def _kernel_degrees(term: Expr, x: Symbol) -> dict[Expr, Expr]:
    """{kernel: degree} for the factors of a term that are not rational in
    x: f(x), log(x), exp(l x) and powers with a symbolic exponent, x**(2 n - 1)
    as x**n with the degree 2.

    >>> from sympy import Function, symbols
    >>> x, n, a = symbols("x n a")
    >>> _kernel_degrees(a * log(x) ** 2 * x ** (2 * n - 1), x)
    {log(x): 2, x**n: 2}
    """
    degrees: dict[Expr, Expr] = {}
    for factor in Mul.make_args(term):
        if factor.is_rational_function(x):
            continue
        base, exponent = factor.as_base_exp()
        for part in Add.make_args(expand(exponent)):
            degree, rest = part.as_coeff_Mul()
            kernel = base**rest
            if not kernel.is_rational_function(x):
                degrees[kernel] = degrees.get(kernel, S.Zero) + degree
    return dict(sorted(degrees.items(), key=lambda item: str(item[0])))


def _by_kernel(e: Expr, x: Symbol) -> dict[Expr, dict[Expr, Expr]]:
    """{kernel: {degree: coefficient}} of the terms of e that contain the kernel.

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> f = Function("f")(x)
    >>> _by_kernel((a * x + 1) * f + x, x)
    {f(x): {1: a*x + 1}}
    """
    result: dict[Expr, dict[Expr, Expr]] = {}
    for term in Add.make_args(expand(e)):
        for kernel, degree in _kernel_degrees(term, x).items():
            parts = result.setdefault(kernel, {})
            parts[degree] = parts.get(degree, S.Zero) + term / kernel**degree
    return result


def kernel_particular(P: Expr, Q: Expr, x: Symbol) -> Expr | None:
    """A solution w of w' + w**2 + P w + Q = 0 (w = y'/y for y'' + P y' + Q y =
    0) free of a function K in P and Q (handbook 2.1.9: K = f(x) arbitrary;
    2.1.5 to 2.1.8: K = log(x)**n, sin(x)**n, ...): the coefficients of each
    power of K vanish on their own, w = -Q_j/P_j; None if there is none.

    >>> from sympy import Function, symbols
    >>> x, a, b = symbols("x a b")
    >>> f = Function("f")(x)
    >>> kernel_particular(f, -(a * x + 1) * f / x - a * (a * x + 2) / x, x)
    a + 1/x
    """
    in_P, in_Q = _by_kernel(P, x), _by_kernel(Q, x)
    t = Dummy("x", positive=True)
    tried = set()
    for kernel, parts in in_P.items():
        for degree, p in parts.items():
            w = simplify(-in_Q.get(kernel, {}).get(degree, S.Zero) / p)
            if w in tried or w.has(S.NaN, S.ComplexInfinity):
                continue
            tried.add(w)
            Pt, Qt, wt = (e.subs(x, t) for e in (P, Q, w))
            if _vanishes([wt.diff(t), wt**2, Pt * wt, Qt]):
                return w
    return None


def circular_solutions(a: Sequence[Expr], x: Symbol) -> list[Expr]:
    """The solutions of y^(n) + sum a_k y^(k) = 0 among g and x g, g = sinh u,
    cosh u (sin u, cos u) for the arguments u of the hyperbolic (trigonometric)
    functions of x in the a_k, tested numerically: handbook 3.1.4.93-98,
    coth(l x) as the logarithmic derivative.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> circular_solutions([2 * a**3 * coth(a * x), -3 * a**2, S.Zero], x)
    [sinh(a*x), x*sinh(a*x)]
    """
    t = Dummy("x", positive=True)
    pairs = {
        (HyperbolicFunction, sinh, cosh): set[Expr](),
        (TrigonometricFunction, sin, cos): set[Expr](),
    }
    for (kind, *_), arguments in pairs.items():
        for c in a:
            arguments |= {g.args[0] for g in c.atoms(kind) if g.has(x)}
    candidates = (
        m * g(u)
        for (_, *functions), arguments in pairs.items()
        for u in sorted(arguments, key=str)
        for g in functions
        for m in (S.One, x)
    )
    return [
        f
        for f in candidates
        if _vanishes([(c * f.diff(x, k)).subs(x, t) for k, c in enumerate([*a, S.One])])
    ]


def _kernel_operators(a: Sequence[Expr], x: Symbol) -> Iterator[list[list[Expr]]]:
    """For each function K in the coefficients of sum a_k D^k the operators of
    the powers of K (K as in _kernel_degrees), of low order first."""
    split = [_by_kernel(c, x) for c in a]
    for kernel in sorted(set().union(*split), key=str):
        degrees = set().union(*(parts.get(kernel, {}) for parts in split))
        operators = {d: [parts.get(kernel, {}).get(d, S.Zero) for parts in split] for d in degrees}
        free = [c - Add(*(o[k] * kernel**d for d, o in operators.items())) for k, c in enumerate(a)]
        t = Dummy("x", positive=True)
        found = [_trimmed(o, x, t) for o in (*operators.values(), [expand(c) for c in free])]
        yield sorted((o for o in found if o), key=lambda o: (len(o), str(o)))


def kernel_factor(a: Sequence[Expr], x: Symbol) -> tuple[list[Expr], list[Expr]] | None:
    """Q and M, monic, with D^n + sum a_k D^k = Q o M, 0 < order M < n: M is
    the greatest common right divisor of the operators of the powers of a
    function K in the coefficients (after the denominators are cleared); its
    solutions are those free of K (handbook 3.1.9, 4.1.6). None if there are
    none.

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> f = Function("f")(x)
    >>> kernel_factor([-(a**2) * f, -(a**2), f], x)  # exp(a x), exp(-a x)
    ([f(x), 1], [-a**2, 0, 1])
    """
    fractions = [together(c).as_numer_denom() for c in a]
    common = lcm([d for _, d in fractions])
    cleared = [expand(c * cancel(common / d)) for c, d in fractions] + [expand(common)]
    for operators in _kernel_operators(cleared, x):
        M = operators[0]
        for other in operators[1:]:
            rest = other
            while rest and len(M) > 1:
                M = [_normal(c / M[-1], x) for c in M]
                M, rest = (rest, M) if len(rest) < len(M) else (M, rest)
                M = [_normal(c / M[-1], x) for c in M]
                rest = _divided(rest, M, x)[1]
        if 1 < len(M) <= len(a):
            M = [_normal(c / M[-1], x) for c in M]
            Q, rest = _divided([*a, S.One], M, x)
            if not rest:
                return [_normal(c, x) for c in Q], M
    return None


def _adjoint(a: Sequence[Expr], x: Symbol) -> list[Expr]:
    """The monic adjoint of the monic sum a_k D^k: (-1)^n sum (-1)^k D^k o a_k.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> f = Function("f")(x)
    >>> _adjoint([f.diff(x), f, S.One], x)
    [0, -f(x), 1]
    """
    n = len(a) - 1
    result = [S.Zero] * (n + 1)
    for k, c in enumerate(a):
        for j in range(k + 1):
            result[k - j] += (-1) ** (n - k) * binomial(k, j) * c.diff(x, j)
    return [_normal(c, x) for c in result]


def kernel_left_factor(a: Sequence[Expr], x: Symbol) -> tuple[list[Expr], list[Expr]] | None:
    """Q and M as kernel_factor, Q (instead of M) free of a function K in the
    coefficients: kernel_factor of the adjoint (handbook 2.1.9.64, 65).

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> f = Function("f")(x)
    >>> kernel_left_factor([f.diff(x) - a * f, f - a], x)  # (D - a)(D + f)
    ([-a, 1], [f(x), 1])
    """
    factors = kernel_factor(_adjoint([*a, S.One], x)[:-1], x)
    if factors is None:
        return None
    return _adjoint(factors[1], x), _adjoint(factors[0], x)


def _may_have_common_root(e: Expr, k: Symbol, n: int, t: Symbol) -> bool:
    """False if e(k, t), a polynomial of degree n in k, has no root k common to
    all t: at random parameters none of the roots at one t is one at another
    t. Before _common_roots, which is slow with several parameters or an
    arbitrary function (PZ 3.1.5.11); True where e has no numeric value.

    >>> from sympy import symbols
    >>> k, t, a = symbols("k t a")
    >>> _may_have_common_root((k - a) * (k + t), k, 2, t)
    True
    >>> _may_have_common_root((k - a * t) * (k + t), k, 2, t)
    False
    """
    rng = random.Random(4)

    def number() -> Rational:
        return Rational(rng.randint(51, 149), 100)

    functions = {
        f: number() + number() * exp(number() * Add(*f.args))
        for f in sorted(e.atoms(AppliedUndef), key=str)
    }
    if functions:
        e = e.subs(functions).doit()
    point: dict[Basic, Expr] = {v: number() for v in sorted(e.free_symbols - {k, t}, key=str)}
    nodes = [Integer((-1) ** j * ((j + 1) // 2)) for j in range(n + 1)]
    with workdps(30):
        inverse = matrix([[int(c) ** (n - j) for j in range(n + 1)] for c in nodes]) ** -1
        polynomials = []
        for _ in range(3):
            point[t] = number()
            values = [numeric_value(e, {**point, k: c}) for c in nodes]
            if any(v is None or not isfinite(v) for v in values):
                return True
            polynomials.append(list(inverse * matrix(values)))
        first = polynomials[0]
        size = max(abs(c) for c in first)
        while first and abs(first[0]) <= 1e-9 * size:
            first = first[1:]
        if size == 0:
            return True
        try:
            candidates = polyroots(first, maxsteps=100, extraprec=60) if len(first) > 1 else []
        except NoConvergence:
            return True
        return any(
            all(
                abs(polyval(p, c)) <= 1e-4 * polyval([abs(q) for q in p], abs(c))
                for p in polynomials[1:]
            )
            for c in candidates
        )
