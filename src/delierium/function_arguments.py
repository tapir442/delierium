"""First-order ODEs with arbitrary functions of x and y: an argument u of such
a function as the new variable (Polyanin-Zaitsev 1.7, #276).

For y' = R(x, y) with f(u(x, y)), g(u(x, y)), ... and a second variable s (x, y
or another such argument), ds/du = K(s, u). Two forms are solved:

* K = A(s) B(u): int ds/A = int B du + C1,
* K phi'(s) = a(u) phi(s) + b(u): linear in phi(s) = s, log s, a power of s or
  an exponential (the Bernoulli equations are among them).

A and B, or a and b, are values of K at fixed s or u, so no simplification has
to separate the variables; that K has the form is tested numerically, with
functions put in for the arbitrary ones.
"""

import itertools
from collections.abc import Callable, Iterable, Iterator

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    I,
    Pow,
    Rational,
    S,
    Symbol,
    acosh,
    acoth,
    asinh,
    atanh,
    cancel,
    cos,
    cosh,
    cot,
    coth,
    exp,
    expand,
    expand_power_base,
    expand_trig,
    factor_terms,
    fraction,
    linsolve,
    log,
    pi,
    powdenest,
    powsimp,
    radsimp,
    sin,
    sinh,
    solve,
    symbols,
    tan,
    tanh,
    together,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction, InverseHyperbolicFunction
from sympy.functions.elementary.trigonometric import (
    InverseTrigonometricFunction,
    TrigonometricFunction,
)
from sympy.polys.polyerrors import PolynomialError

from delierium.kernel_factors import _vanishes

# where K is evaluated; for trigonometric functions of s first where those are simple
_VALUES = (S.One, S.Half, Rational(1, 3), S(2), Rational(2, 7))
_ANGLES = (pi / 4, pi / 3)
_INVERSES = {sinh: asinh, cosh: acosh, tanh: atanh, coth: acoth}
_QUOTIENTS = {
    tan: lambda z: sin(z) / cos(z),
    cot: lambda z: cos(z) / sin(z),
    tanh: lambda z: sinh(z) / cosh(z),
    coth: lambda z: cosh(z) / sinh(z),
}
# larger expressions are not simplified
_SIMPLIFY_OPS = 150


def _arguments(rhs: Expr, x: Symbol, w: Symbol) -> list[Expr]:
    """The arguments of the arbitrary functions in rhs that hold x or w.

    >>> from sympy import Function, symbols
    >>> x, w = symbols("x w")
    >>> f, g = symbols("f g", cls=Function)
    >>> _arguments(f(x * w) + g(w), x, w)
    [w, w*x]
    """
    found = {a for f in rhs.atoms(AppliedUndef) for a in f.args if a.has(x, w)}
    return sorted(found, key=lambda a: (a.count_ops(), str(a)))


def _powers(e: Expr) -> Expr:
    """e with its powers combined; the variables are positive.

    >>> from sympy import symbols
    >>> u, k, n = symbols("u k n", positive=True)
    >>> _powers((u**k) ** (n / (k * n + k)) * u ** (1 / (n + 1)))
    u
    """
    e = powsimp(powdenest(expand_power_base(e), force=True))
    long = {p: p.base ** cancel(p.exp) for p in e.atoms(Pow) if p.exp.is_Add or p.exp.is_Mul}
    return e.xreplace(long)


def _plain(e: Expr) -> Expr:
    """sin(2 atan(z)), cosh(asinh(z)), ... by z.

    >>> from sympy import atan, sin, symbols
    >>> z = symbols("z")
    >>> _plain(sin(2 * atan(z)))
    2*z/(z**2 + 1)
    """
    direct = (TrigonometricFunction, HyperbolicFunction)
    inverse = (InverseTrigonometricFunction, InverseHyperbolicFunction)
    composed = {f: expand_trig(f) for f in e.atoms(*direct) if f.args[0].has(*inverse)}
    return e.xreplace(composed)


def _inverse(u: Expr, z: Symbol, value: Expr) -> Expr | None:
    """z with u(z) = value, the shortest one; None if solve finds none. A
    hyperbolic function by its inverse, solve would give logarithms.

    >>> from sympy import sinh, symbols
    >>> x, w, u = symbols("x w u", positive=True)
    >>> _inverse(x * sinh(w), w, u)
    asinh(u/x)
    """
    hyperbolic = [h for h in u.atoms(HyperbolicFunction) if h.has(z)]
    if len(hyperbolic) == 1:
        h = Dummy("h")
        (outer,) = hyperbolic
        if not (rest := u.xreplace({outer: h})).has(z) and outer.func in _INVERSES:
            root = _inverse(rest, h, value)
            return None if root is None else _inverse(outer.args[0], z, _INVERSES[outer.func](root))
    try:
        roots = solve(u - value, z)
    except (NotImplementedError, TypeError, ValueError):
        return None
    roots = [_powers(r) for r in roots if isinstance(r, Expr) and not r.has(S.NaN)]
    return min(roots, key=lambda r: (r.count_ops(), str(r)), default=None)


def _in_new_variables(
    rhs: Expr, old: tuple[Symbol, Symbol], new: tuple[Expr, Expr], names: tuple[Symbol, Symbol]
) -> Expr | None:
    """ds/du as an expression in the names (s, u) for new = (s(x, w), u(x, w));
    None if x and w cannot be expressed by s and u.

    >>> from sympy import Function, symbols
    >>> x, w, s, u = symbols("x w s u", positive=True)
    >>> f = Function("f")
    >>> _in_new_variables(f(x * w), (x, w), (x, x * w), (s, u))
    1/(s*f(u) + u/s)
    """
    x, w = old
    s_of, u_of = new
    s, u = names
    # f(u(x, w)) -> f(u) before x and w are replaced
    marked = {
        f: f.func(*(u if a == u_of else s if a == s_of else a for a in f.args))
        for f in rhs.atoms(AppliedUndef)
    }
    rate = rhs.xreplace(marked)
    ds, du = (v.diff(x) + v.diff(w) * rate for v in (s_of, u_of))
    if du == 0 or ds == 0:
        return None
    first, second = (w, x) if u_of.has(w) and s_of != w else (x, w)
    if not u_of.has(first):
        return None
    root = _inverse(u_of, first, u)
    if root is None:
        return None
    if s_of == second:
        other: Expr | None = s
    else:
        other = _inverse(_powers(s_of.subs(first, root)), second, s)
        if other is None or other.has(first, second):
            return None
    values = {first: root.subs(second, other), second: other}
    K = _powers(_plain((ds / du).subs(values, simultaneous=True)))
    return None if K.has(x, w, S.NaN, S.ComplexInfinity) else K


def _regular(e: Expr) -> bool:
    return e != 0 and not e.has(S.NaN, S.ComplexInfinity, S.Infinity, S.NegativeInfinity)


def _functions_one(e: Expr, value: Expr = S.One) -> Expr:
    """e with 1 (value) for every value f(c) of an arbitrary function at a number: a
    factor of K in one variable does not depend on them."""
    return e.replace(
        lambda z: isinstance(z, AppliedUndef) and all(a.is_number for a in z.args),
        lambda z: value,
    )


def _tidy(e: Expr) -> Expr:
    """e with common factors cancelled, exp and roots combined; e itself where
    it is large or that makes it longer.

    >>> from sympy import Function, sin, symbols
    >>> u = symbols("u", positive=True)
    >>> _tidy((u * sin(1) + Function("f")(u) * sin(1)) / sin(1))
    u + f(u)
    """
    if e.count_ops() > _SIMPLIFY_OPS:
        return e
    try:
        shorter = _powers(cancel(_powers(e)))
        # powers of one base meet only after cancel
        shorter = factor_terms(_powers(cancel(shorter)))
        forms = [e, shorter]
        if e.has(*_QUOTIENTS):
            plain = e
            for quotient, value in _QUOTIENTS.items():
                plain = plain.replace(quotient, value)
            forms.append(_powers(cancel(plain)))
    except (NotImplementedError, PolynomialError):
        return e
    # radsimp may not end with sqrt(2) and sqrt(1 - 2 u**2) (PZ 1.7.4.16)
    roots = {p.base for p in e.atoms(Pow) if p.exp.is_Rational and p.exp.q > 1}
    if len(roots) == 1 and not e.has(I):
        forms.append(_powers(radsimp(e)))
    return min(forms, key=lambda z: z.count_ops())


def _separated(K: Expr, s: Symbol, u: Symbol) -> tuple[Expr, Expr] | None:
    """A(s), B(u) with K = A B, None if there are none.

    >>> from sympy import Function, symbols
    >>> s, u = symbols("s u", positive=True)
    >>> f = Function("f")
    >>> K = (f(u) + u) * s**2
    >>> _separated(K, s, u)
    (s**2, u + f(u))
    """
    angles = _ANGLES if K.has(TrigonometricFunction) else ()
    # asin(u/sin(s)) is real for a small u
    of_u = _VALUES[1:] if angles else _VALUES
    # f - 1 is a factor in PZ 2.9.3.39: also with f = 2
    for f1, s1, u1 in itertools.product((S.One, S(2)), (*angles, *_VALUES), of_u):
        corner = _functions_one(K.subs({s: s1, u: u1}), f1)
        if not _regular(corner):
            continue
        # K(s, u) K(s1, u1) = K(s, u1) K(s1, u) first: _tidy may not end (PZ 2.2.3.3)
        if not _vanishes([K * K.subs({s: s1, u: u1}), -K.subs(u, u1) * K.subs(s, s1)]):
            return None
        # the constant factor of A goes to B, where it cancels
        A = _tidy(_functions_one(K.subs(u, u1), f1)).as_independent(s, as_Add=False)[1]
        at_s1 = _functions_one(A.subs(s, s1), f1)
        if not (_regular(A) and _regular(at_s1)):
            continue
        B = _tidy(_functions_one(K.subs(s, s1), f1) / at_s1)
        return (A, B) if _regular(B) and _vanishes([K, -A * B]) else None
    return None


def _scales(K: Expr, s: Symbol) -> Iterator[Expr]:
    """phi(s) to try: s, log s, the powers and exponentials that occur in K.

    >>> from sympy import symbols
    >>> s, k, a = symbols("s k a", positive=True)
    >>> list(_scales(s**k + 1, s))
    [s, log(s), s**k, s**(-k), s**(1 - k), s**(k + 1), s**(-k - 1)]
    """
    yield s
    yield log(s)
    seen = {s}
    for p in sorted(K.atoms(exp), key=str):
        c = p.exp.coeff(s)
        if c != 0:
            for phi in (exp(c * s), exp(-c * s)):
                if phi not in seen:
                    seen.add(phi)
                    yield phi
    exponents = {p.exp for p in K.atoms(Pow) if p.base == s and not p.exp.has(s)}
    for e in sorted(exponents, key=str):
        for k in (e, -e, 1 - e, 1 + e, -1 - e):
            phi = s**k
            if k != 0 and phi not in seen:
                seen.add(phi)
                yield phi


def _linear_in(K: Expr, s: Symbol) -> tuple[Expr, Expr, Expr] | None:
    """phi(s), a(u), b(u) with K phi' = a phi + b, None if there are none.

    >>> from sympy import Function, symbols
    >>> s, u = symbols("s u", positive=True)
    >>> f = Function("f")
    >>> K = f(u) * s + u * s**3
    >>> _linear_in(K, s)
    (s**(-2), -2*f(u), -2*u)
    """
    for phi in _scales(K, s):
        L = _powers(K * phi.diff(s))
        for s1, s2 in ((S.One, S(2)), (S(2), S(3)), (S.Half, S.One)):
            f1, f2 = phi.subs(s, s1), phi.subs(s, s2)
            L1, L2 = L.subs(s, s1), L.subs(s, s2)
            if f1 == f2 or not all(e.is_finite is not False for e in (L1, L2)):
                continue
            a = _tidy(together((L2 - L1) / (f2 - f1)))
            b = _tidy(together(L1 - a * f1))
            if a.has(S.NaN, S.ComplexInfinity) or b.has(S.NaN, S.ComplexInfinity):
                continue
            if _vanishes([L, -a * phi, -b]):
                return phi, a, b
            break
    return None


def _pairs(rhs: Expr, x: Symbol, w: Symbol) -> Iterator[tuple[Expr, Expr]]:
    """The variables (s, u) to try, u an argument of an arbitrary function."""
    arguments = _arguments(rhs, x, w)
    both = [a for a in arguments if a.has(x) and a.has(w)]
    for u in both:
        yield x, u
        yield w, u
        # the angle where u is a function of x**2 +- w**2
        yield w / x, u
        for s in both:
            if s != u:
                yield s, u
    if not both:
        yield x, w
        yield w, x


def _simple_factor(P: Expr, Q: Expr, x: Symbol, w: Symbol) -> Expr | None:
    """mu = x**i w**j exp(k x + l w) with mu (P dx + Q dw) exact; None if
    there is none.

    >>> from sympy import exp, symbols
    >>> x, w = symbols("x w", positive=True)
    >>> _simple_factor(exp(x) + w, 2 * x, x, w)
    1/sqrt(x)
    """
    i, j, k, l = unknowns = symbols("i j k l", cls=Dummy)
    exact = x * w * (P.diff(w) - Q.diff(x)) + P * x * (j + l * w) - Q * w * (i + k * x)
    coefficients: dict[Expr, Expr] = {}
    for term in Add.make_args(expand(powsimp(expand(exact)))):
        factor, rest = powsimp(term).as_independent(x, w, *term.atoms(AppliedUndef), as_Add=False)
        coefficients[rest] = coefficients.get(rest, S.Zero) + factor
    for solution in linsolve(list(coefficients.values()), *unknowns):
        i, j, k, l = (e.subs(dict.fromkeys(unknowns, 0)) for e in solution)
        return _powers(x**i * w**j * exp(k * x + l * w))
    return None


def _exact_relation(
    rhs: Expr, x: Symbol, w: Symbol, quadrature: Callable[[Expr, Symbol], Expr]
) -> Expr | None:
    """F with F(x, w) = C1 the solution of w' = rhs, by _simple_factor. The
    terms of mu P are integrated one by one: those with an arbitrary function
    of x hold no w.

    >>> from sympy import Function, Integral, symbols
    >>> x, w = symbols("x w", positive=True)
    >>> f = Function("f")
    >>> _exact_relation(-(f(x) + w) / x, x, w, lambda e, t: Integral(e, t).doit())
    w*x + Integral(f(x), x)
    """
    M, N = fraction(rhs)
    P, Q = -M, N
    mu = _simple_factor(P, Q, x, w)
    if mu is None:
        return None
    F = S.Zero
    # exp(k x + l w) split, x**(n - 1) x combined
    for term in Add.make_args(expand(mu * P)):
        factor, integrand = term.as_independent(x, as_Add=False)
        integrand = powsimp(integrand)
        if integrand.has(w):
            return None
        F += factor * quadrature(integrand, x)
    rest = powsimp(expand(powsimp(expand(mu * Q)) - powsimp(expand(F.diff(w)))))
    return None if rest.has(x) else F + quadrature(rest, w)


def argument_solution(
    rhs: Expr,
    x: Symbol,
    w: Symbol,
    constant: Symbol,
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Eq | None:
    """The general solution of w' = rhs(x, w), a relation in x and w, by an
    argument of an arbitrary function as the new variable; None if ds/du has
    neither form (see the module).

    >>> from sympy import Function, Integral, symbols
    >>> x, w, C1 = symbols("x w C1")
    >>> f = Function("f")
    >>> argument_solution(f(x + w), x, w, C1, lambda e, t: Integral(e, t))
    Eq(Integral(1, (_s, x)) - Integral(1/(f(_u) + 1), (_u, w + x)), C1)
    """
    if not rhs.has(AppliedUndef):
        return None
    positive = {v: Dummy(v.name, positive=True) for v in {x, w} | rhs.free_symbols}
    back = {p: v for v, p in positive.items()}
    X, W = positive[x], positive[w]
    s, u = Dummy("s", positive=True), Dummy("u", positive=True)
    rhs = rhs.xreplace(positive)
    if (relation := _exact_relation(rhs, X, W, quadrature)) is not None:
        return Eq(relation.xreplace(back), constant)
    forms = list(_forms(rhs, (X, W), (s, u)))
    if not forms:
        return None
    if len(forms[-1][1]) == 2:
        new, (A, B) = forms[-1]
        relation = quadrature(1 / A, s) - quadrature(B, u)
    else:
        new, (phi, a, b) = min(forms, key=lambda form: _length(form[1]))
        factor = exp(-quadrature(a, u))
        relation = phi * factor - quadrature(b * factor, u)
    values = dict(zip((s, u), new, strict=True))
    return Eq(relation.subs(values, simultaneous=True).xreplace(back), constant)


def _forms(
    rhs: Expr, old: tuple[Symbol, Symbol], names: tuple[Symbol, Symbol]
) -> Iterator[tuple[tuple[Expr, Expr], tuple[Expr, ...]]]:
    """The variables (s, u) with a solved form of ds/du = K, and that form:
    phi, a, b (_linear_in) or, then the last one, A, B (_separated).

    >>> from sympy import Function, symbols
    >>> x, w, s, u = symbols("x w s u", positive=True)
    >>> list(_forms(Function("f")(x + w), (x, w), (s, u)))
    [((x, w + x), (1, 1/(f(u) + 1)))]
    """
    s, u = names
    for new in _pairs(rhs, *old):
        K = _in_new_variables(rhs, old, new, names)
        if K is None:
            continue
        if (separated := _separated(K, s, u)) is not None:
            yield new, separated
            return
        if (linear := _linear_in(K, s)) is not None:
            yield new, linear


def _length(expressions: Iterable[Expr]) -> int:
    return sum(e.count_ops() for e in expressions)
