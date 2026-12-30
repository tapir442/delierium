"""Second-order ODEs with arbitrary functions, integrated twice by
coordinates s(x, y) and z(x, y, y') (Polyanin-Zaitsev 2.9, #276).

s and z are chosen such that dz/ds = K(s, z) on the solutions, free of the
third variable. Both steps are separable or linear equations (contact_curves):

* dz/ds = K gives z(s) or s(z), the first constant C1; with t = s or t = z,
  s = S(t) and z = Z(t) on a solution.
* dv/dt for v = x or v = y, the other variables from s(x, y) = S(t) and
  z(x, y, y') = Z(t), gives v(t), the second constant C2.

With t = s this is a relation between x and y, with t = z a curve
x(t), y(t). s and z are arguments of the arbitrary functions, bases of
powers, or y' with a factor that removes a term of the ODE. Where a root is
taken for y', both branches are returned, one for other roots.
"""

from collections.abc import Callable, Iterator, Sequence
from typing import Any

from sympy import (
    Add,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Pow,
    Rational,
    S,
    Symbol,
    cos,
    cosh,
    cot,
    coth,
    exp,
    exp_polar,
    expand,
    hyper,
    log,
    pi,
    simplify,
    sin,
    sinh,
    sqrt,
    tan,
    tanh,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.hyperbolic import HyperbolicFunction
from sympy.functions.elementary.trigonometric import TrigonometricFunction

from delierium.contact_curves import (
    Curve,
    _along,
    _eliminated,
    _marked,
    _root,
    _short,
    contact_solution,
)
from delierium.function_arguments import _powers
from delierium.kernel_factors import _vanishes

# simplify is slow on larger expressions
_SIMPLIFY_OPS = 150
# expand and powsimp may not end on larger ones (PZ 2.9.1.16)
_EXPAND_OPS = 60

type Jet = tuple[Symbol, Symbol, Symbol, Symbol]
type Pair = tuple[Expr, Expr]
type Quadrature = Callable[[Expr, Symbol], Expr]
type First = tuple[Symbol, Expr, Expr, Expr]


def _total(e: Expr, jet: Jet, second: Expr) -> Expr:
    """de/dx with y'' = second, e free of y''.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q")
    >>> _total(x * p - y, (x, y, p, q), q)
    q*x
    """
    x, y, p, _ = jet
    return e.diff(x).doit() + p * e.diff(y) + second * e.diff(p)


def _absorbing(second: Expr, jet: Jet, quadrature: Quadrature) -> list[Expr]:
    """y' exp(-int h dx) for a term h(x) y' of y'', y' exp(-int h dy) for a
    term h(y) y'**2: with these as z the term is gone.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> f = Function("f")
    >>> _absorbing(p / x + f(y) * p**3, (x, y, p, q), lambda e, v: e.integrate(v))
    [p/x]
    """
    x, y, p, _ = jet
    found = []
    for v, power in ((x, 1), (y, 2)):
        terms = [t / p**power for t in Add.make_args(expand(second))]
        h = Add(*(t for t in terms if t.free_symbols.isdisjoint({x, y, p} - {v})))
        if h != 0:
            exponent = _elementary(h, v)
            found.append(_powers(p * exp(-(quadrature(h, v) if exponent is None else exponent))))
    return found


def _squares(second: Expr, s: Sequence[Expr], jet: Jet) -> list[Expr]:
    """(du/dx)**2 / (c u_y) for a term c(x) d(u) f(u) of y'', u in s: with this as z,
    y'' + a(x) y' + b(x) y = c(x) f(u) becomes dz/du = 2 f(u) + ... where
    it is autonomous in u and int sqrt(c/u_y) dx (PZ 2.9.1.21-45).

    >>> from sympy import Function, sqrt, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> f, u = Function("f"), y / x
    >>> _squares(f(u) / x**3, [u], (x, y, p, q))
    [x**4*(p/x - y/x**2)**2]
    >>> _squares(f(u) / y**3, [u], (x, y, p, q))
    [x**4*(p/x - y/x**2)**2]
    """
    _, y, p, _ = jet
    found = []
    for u in s:
        for f in sorted(second.atoms(AppliedUndef), key=str):
            if u in f.args and u.has(y):
                name = Dummy("f")
                rate = _powers(second.xreplace({f: name}).diff(name) * u.diff(y))
                # c(x) up to a factor: at u = 1
                at_one = _root(u - 1, y)
                if rate == 0 or rate.has(p, name) or at_one is None:
                    continue
                c = _cancelled(rate.subs(y, at_one))
                if c != 0 and not c.has(y, S.NaN, S.ComplexInfinity):
                    found.append(_powers(_total(u, jet, S.Zero) ** 2 / c))
    return found


def _candidates(
    equation: Expr, second: Expr | None, jet: Jet, quadrature: Quadrature
) -> tuple[list[Expr], list[Expr]]:
    """The s and the z to try.

    >>> from sympy import Function, Integral, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> second = Function("f")(x**2 * y) * (x * p - y) ** 3
    >>> s, z = _candidates(q - second, second, (x, y, p, q), Integral)
    >>> s, z
    ([x**2*y, x, y], [p*x - y, p, p*x/(2*y), p/y])
    """
    x, y, p, q = jet
    functions = sorted(equation.atoms(AppliedUndef), key=str)
    arguments = [a for f in functions for a in f.args]
    bases = [w.base for w in sorted(equation.atoms(Pow), key=str)]
    s = [a for a in arguments if a.has(x, y) and not a.has(p, q)]
    both = [a for a in s if a.has(x) and a.has(y)]
    z = [a for a in (*arguments, *bases) if a.has(p) and not a.has(q)]
    z += [p, *(_powers(p * a.diff(y) / a.diff(x)) for a in both), p / y]
    if second is not None:
        z += _absorbing(second, jet, quadrature)
        z += _squares(second, s, jet)
    return list(dict.fromkeys([*s, x, y])), list(dict.fromkeys(z))


def _cancelled(K: Expr) -> Expr:
    """K in a short form, sin, sinh, ... by simplify.

    >>> from sympy import cosh, sinh, symbols
    >>> x = symbols("x", positive=True)
    >>> _cancelled(sinh(2 * x) / sinh(x) - 2 * cosh(x) + x**2 / x)
    x
    """
    if K.has(TrigonometricFunction, HyperbolicFunction) and K.count_ops() < _SIMPLIFY_OPS:
        return _powers(simplify(K))
    return _short(K)


def _simple_value(K: Expr, v: Symbol) -> Expr:
    """A value of v with short sin, cos, ... in K: 1 without them.

    >>> from sympy import sin, sinh, symbols
    >>> v, a = symbols("v a", positive=True)
    >>> [_simple_value(K, v) for K in (v + a, sin(a * v), sinh(v))]
    [1, pi/(4*a), log(1 + sqrt(2))]
    """
    for f in sorted(K.atoms(TrigonometricFunction, HyperbolicFunction), key=str):
        c = f.args[0].coeff(v)
        if c != 0 and not (f.args[0] - c * v).has(v):
            return (pi / 4 if isinstance(f, TrigonometricFunction) else log(1 + sqrt(2))) / c
    return S.One


def _elementary(e: Expr, v: Symbol) -> Expr | None:
    """int e dv = c log h for h = sin, cos, sinh, cosh or c h for h = tan,
    cot, tanh, coth of an argument in e, where SymPy returns sec or
    tanh - 1; None in other cases.

    >>> from sympy import cosh, symbols, tan
    >>> v = symbols("v", positive=True)
    >>> _elementary(2 / tan(v), v), _elementary(cosh(v) ** (-2), v), _elementary(v, v)
    (2*log(sin(v)), tanh(v), None)
    """
    for f in sorted(e.atoms(TrigonometricFunction, HyperbolicFunction), key=str):
        u = f.args[0]
        circular = isinstance(f, TrigonometricFunction)
        logarithms = [log(h(u)) for h in ((sin, cos) if circular else (sinh, cosh))]
        for F in (*logarithms, *(h(u) for h in ((tan, cot) if circular else (tanh, coth)))):
            if F.diff(v) != 0 and not (c := simplify(e / F.diff(v))).has(v):
                return c * F
    return None


def _free(K: Expr, variables: Sequence[Symbol]) -> Expr | None:
    """K without the variables, None if it depends on them.

    >>> from sympy import symbols
    >>> s, x = symbols("s x", positive=True)
    >>> _free((s * x + x) / x, [x]), _free(s + x, [x])
    (s + 1, None)
    """
    K = _cancelled(K)
    for v in variables:
        if K.has(v):
            fixed = _cancelled(K.subs(v, _simple_value(K, v)))
            if fixed.has(S.NaN, S.ComplexInfinity) or not _vanishes([K, -fixed]):
                return None
            K = fixed
    return K


def _is_function_of(K: Expr, pair: Pair, jet: Jet) -> bool:
    """K(x, y, y') depends on s and z only: the Jacobian determinant of K, s,
    z vanishes numerically. Fast, and no simplification that may not end.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> f = Function("f")
    >>> [_is_function_of(f(y / x) * K, (y / x, p), (x, y, p, q)) for K in (p, x)]
    [True, False]
    """
    s, z = pair
    a, b, c = ([e.diff(v) for v in jet[:3]] for e in (K, s, z))
    terms = [
        sign * a[i] * b[j] * c[k]
        for i, j, k, sign in (
            (0, 1, 2, 1),
            (1, 2, 0, 1),
            (2, 0, 1, 1),
            (0, 2, 1, -1),
            (1, 0, 2, -1),
            (2, 1, 0, -1),
        )
    ]
    return _vanishes(_concrete([t for t in terms if t != 0]))


def _concrete(terms: list[Expr]) -> list[Expr]:
    """The terms with the same polynomial for all occurrences of an arbitrary
    function, also in integrals and derivatives.

    >>> from sympy import Function, Integral, symbols
    >>> x, r = symbols("x r", positive=True)
    >>> f = Function("f")
    >>> _concrete([f(x), -Integral(f(r), (r, x)).diff(x)]) == _concrete([f(x), -f(x)])
    True
    """
    names = sorted({f.func for e in terms for f in e.atoms(AppliedUndef)}, key=str)
    number = {f: k for k, f in enumerate(names)}

    def value(f: Expr) -> Expr:
        n = 5 * number[f.func]
        return Rational(n + 17, 23) + Add(
            *(Rational(n + 3 * k + 7, 19) * u + u**2 / (n + k + 3) for k, u in enumerate(f.args))
        )

    return [e.replace(lambda f: isinstance(f, AppliedUndef), value).doit() for e in terms]


def _in_pair(e: Expr, pair: Pair, names: tuple[Symbol, Symbol], jet: Jet) -> Expr | None:
    """e(x, y, y') as a function of s and z, None if it is none.

    >>> from sympy import symbols
    >>> x, y, p, q, s, z = symbols("x y p q s z", positive=True)
    >>> _in_pair(x**2 * p / y, (y / x, p), (s, z), (x, y, p, q))
    >>> _in_pair(x * p / y, (y / x, p), (s, z), (x, y, p, q))
    z/s
    """
    x, y, p, _ = jet
    if not _is_function_of(e, pair, jet):
        return None
    marked = _marked(e, pair, names)
    equations = [pair[0] - names[0], pair[1] - names[1]]
    for unknowns in ((y, p), (x, p), (x, y)):
        if all(e.has(*unknowns) for e in equations):
            values = _eliminated(equations, unknowns)
            if values is not None:
                K = marked.subs(values, simultaneous=True)
                if K.has(S.NaN, S.ComplexInfinity):
                    continue
                K = _free(K, (x, y, p))
                return None if K is None else _even_powers(K)
    return None


def _even_powers(K: Expr) -> Expr:
    """K with 1 for (-1)**(2 m): (-p)**m is (-1)**m p**m in positive symbols,
    again so for p = -z, and z**m is left (PZ 3.3.3.26).

    >>> from sympy import symbols
    >>> z = symbols("z", positive=True)
    >>> m = symbols("m")
    >>> _even_powers((-1) ** (2 * m + 2) * z**m + (-1) ** m * z)
    (-1)**m*z + z**m
    """

    def even(e: Expr) -> bool:
        return all((t.as_coeff_Mul()[0] / 2).is_integer for t in Add.make_args(expand(e)))

    return K.replace(lambda e: isinstance(e, Pow) and e.base == -1 and even(e.exp), lambda e: S.One)


def _without_polar(e: Expr) -> Expr:
    """exp_polar(I*pi) = -1 in the argument of a hypergeometric function.

    >>> from sympy import I, symbols
    >>> z = symbols("z", positive=True)
    >>> _without_polar(hyper((1, 2), (3,), z * exp_polar(I * pi)))
    hyper((1, 2), (3,), -z)
    """
    return e.replace(hyper, lambda a, b, z: hyper(a, b, z.replace(exp_polar, exp)))


def _linear_rate(K: Expr, v: Symbol) -> Pair | None:
    """a, b with K = a v + b, None if K is not linear in v.

    >>> from sympy import symbols
    >>> v, t = symbols("v t", positive=True)
    >>> _linear_rate((v * t + 1) / t, v), _linear_rate(v**2, v)
    ((1, 1/t), None)
    """
    if not K.has(v):
        return S.Zero, K
    # not K at v = 0: v**2/v there is nan
    if (a := _free(K.diff(v), [v])) is None or (b := _free(K - a * v, [v])) is None:
        return None
    return a, b


def _integrated(
    K: Expr, names: tuple[Symbol, Symbol], constant: Symbol, quadrature: Quadrature
) -> Expr | Eq | None:
    """v(t) with dv/dt = K, or a relation (contact_curves._along); integrals
    in K are functions of their upper limit while the form of K is tested.

    >>> from sympy import Function, Integral, symbols
    >>> v, t, r, C1 = symbols("v t r C1", positive=True)
    >>> F = Integral(Function("f")(r), (r, t))
    >>> _integrated(F * v**2, (v, t), C1, lambda e, u: e.integrate(u))
    1/(-C1 - Integral(f(r), (r, t), t))
    """
    v, t = names
    hidden: dict = {}

    def hide(integral: Expr) -> Expr:
        ((r, *_, upper),) = integral.limits
        shape = Integral(integral.function, (r, t))
        name = next((n for n, i in hidden.items() if i == shape), None)
        if name is None:
            name = Function(Dummy("J").name + str(len(hidden)) + "_")
            hidden[name] = shape
        return name(upper)

    def shown(e: Any) -> Any:
        # the hidden integrals may contain others
        while any(f.func in hidden for f in e.atoms(AppliedUndef)):
            e = e.replace(
                lambda f: isinstance(f, AppliedUndef) and f.func in hidden,
                lambda f: hidden[f.func].subs(t, f.args[0]),
            )
        return e

    def simple(e: Expr) -> bool:
        return isinstance(e, Integral) and len(e.limits) == 1 and not e.function.has(v, t)

    def integral(e: Expr, u: Symbol) -> Expr:
        found = _elementary(e, u)
        return _without_polar(quadrature(shown(e), u)) if found is None else found

    K = K.replace(simple, hide)
    if (linear := _linear_rate(K, v)) is not None:
        a, b = linear
        factor = exp(integral(a, t))
        return shown(factor) * (constant + integral(_powers(b / factor), t))
    forms = (K, _powers(expand(K))) if K.count_ops() < _EXPAND_OPS else (K,)
    for form in dict.fromkeys(forms):
        along = _along(form, names, constant, integral, relation=True)
        if along is not None:
            return shown(along)
    return None


def _first(
    K: Expr, names: tuple[Symbol, Symbol], constant: Symbol, quadrature: Quadrature
) -> Iterator[list[First]]:
    """(t, S(t), Z(t), dS/dt) from dz/ds = K, t = s or t = z; also with the
    other sign of the root for z' = f(s)/z and the like (_odd).

    >>> from sympy import Function, Integral, symbols
    >>> s, z, C1 = symbols("s z C1", positive=True)
    >>> f = Function("f")
    >>> list(_first(f(z), (s, z), C1, lambda e, v: Integral(e, v)))
    [[(z, C1 + Integral(1/f(z), z), z, 1/f(z))]]
    >>> [
    ...     [first[2] for first in found]
    ...     for found in _first(s / z, (s, z), C1, lambda e, v: e.integrate(v))
    ... ]
    [[sqrt(2*C1 + s**2), -sqrt(2*C1 + s**2)]]
    """
    s, z = names
    if K == 0:
        yield [(s, s, constant, S.One)]
        return
    along = _integrated(K, (z, s), constant, quadrature)
    if along is not None and not isinstance(along, Eq):
        along = _real_roots(along, K, constant)
        yield [(s, s, value, S.One) for value in ((along, -along) if _odd(K, z) else (along,))]
        return
    along = _integrated(1 / K, (s, z), constant, quadrature)
    if along is not None and not isinstance(along, Eq):
        along = _real_roots(along, K, constant)
        values = (along, -along) if _odd(1 / K, s) else (along,)
        yield [(z, value, z, (1 / K).subs(s, value)) for value in values]


def _real_roots(e: Expr, K: Expr, constant: Symbol) -> Expr:
    """e, a solution for the rate K, with the other sign of the constant where
    a root has -constant in it: sqrt(-C1 - s**2) in positive symbols is
    I sqrt(C1 + s**2) for integrate, the wrong sign where the root is real (PZ
    3.2.4.50, 125, 143). For a root in K also in integer powers: 4/(C1 - s)**2
    from z**(3/2) holds for C1 > s, 4/(-C1 - s)**2 for no positive C1 (3.2.4.28).

    >>> from sympy import symbols
    >>> s, z, C1 = symbols("s z C1", positive=True)
    >>> _real_roots((-C1 - s**2) ** Rational(-5, 2), z, C1)
    (C1 - s**2)**(-5/2)
    >>> [_real_roots((-C1 - s) ** -2, K, C1) for K in (z, sqrt(z) * z)]
    [(-C1 - s)**(-2), (C1 - s)**(-2)]
    """
    roots = any(not power.exp.is_integer for power in K.atoms(Pow))
    signs = {
        c.is_negative
        for power in e.atoms(Pow)
        if (roots or not power.exp.is_integer) and (c := expand(power.base).coeff(constant)) != 0
    }
    return e.subs(constant, -constant) if signs == {True} else e


def _odd(K: Expr, v: Symbol) -> bool:
    """dv/dt = K has the solution -v for each solution v, and K is not linear
    in v (there the constant covers both signs).

    >>> from sympy import symbols
    >>> v, t = symbols("v t", positive=True)
    >>> [_odd(K, v) for K in (t / v, t * v, t + v**3)]
    [True, False, False]
    """
    mirrored = K.subs(v, -v)
    if not K.has(v) or mirrored.has(S.NaN, S.ComplexInfinity):
        return False
    return _vanishes([K, mirrored]) and not _vanishes([K.diff(v) * v, -K])


def _second(
    first: First,
    pair: Pair,
    jet: Jet,
    second: Expr | None,
    constant: Symbol,
    quadrature: Quadrature,
) -> list[Curve]:
    """The solutions from S(t), Z(t): x or y as a function of t; two where z
    is quadratic in y'.

    >>> from sympy import symbols
    >>> x, y, p, q, s, C1, C2 = symbols("x y p q s C1 C2", positive=True)
    >>> integral = lambda e, v: e.integrate(v)
    >>> _second((s, s, C1 * s, S.One), (x, p), (x, y, p, q), p / x, C2, integral)
    [Curve(parameter=None, x=y, y=C1*x**2/2 + C2, second=None, relation=None)]
    >>> found = _second((s, s, C1, S.One), (y, p**2), (x, y, p, q), S.Zero, C2, integral)
    >>> [curve.y for curve in found]
    [C2 + y/sqrt(C1), C2 - y/sqrt(C1)]
    """
    x, y, p, _ = jet
    t, at_s, at_z, rate = first
    slope = _total(pair[0], jet, S.Zero if second is None else second)
    for v, other, speed in ((x, y, S.One), (y, x, p)):
        if not any(e.has(other) for e in pair):
            continue
        # the rate of v by s: speed/slope
        values = _eliminated([pair[0] - at_s, pair[1] - at_z], (other, p))
        if values is None:
            continue
        found = []
        for root in _slopes(values[p], pair[1] - at_z, {other: values[other]}, p):
            M = _powers((rate * speed / slope).subs({**values, p: root}, simultaneous=True))
            along = _rate_integrated(M, (v, t), (other, p), constant, quadrature)
            if along is None:
                continue
            if t == at_s and not pair[0].has(p):
                found.append(_relation(along, v, t, pair[0]))
            elif not isinstance(along, Eq):
                rest = values[other].subs(v, along)
                found.append(Curve(t, along, rest) if v == x else Curve(t, rest, along))
        if found:
            return found
    return []


def _rate_integrated(
    M: Expr,
    names: tuple[Symbol, Symbol],
    others: tuple[Symbol, Symbol],
    constant: Symbol,
    quadrature: Quadrature,
) -> Expr | Eq | None:
    """_integrated for dv/dt = M, None if M depends on the other variables.

    >>> from sympy import symbols
    >>> v, t, y, p, C1 = symbols("v t y p C1", positive=True)
    >>> _rate_integrated(y * t / y, (v, t), (y, p), C1, lambda e, u: e.integrate(u))
    C1 + t**2/2
    """
    if M.has(names[0], *others):
        M = _cancelled(M)
    if M.has(*others, S.NaN, S.ComplexInfinity):
        return None
    return _integrated(M, names, constant, quadrature)


def _relation(along: Expr | Eq, v: Symbol, t: Symbol, s: Expr) -> Curve:
    """v = along(t) or the relation along(v, t) with t = s(x, y).

    >>> from sympy import symbols
    >>> x, y, t = symbols("x y t")
    >>> _relation(t**2, x, t, y)
    Curve(parameter=None, x=x, y=y**2, second=None, relation=None)
    """
    if isinstance(along, Eq):
        return Curve(None, along.lhs.subs(t, s), along.rhs)
    return Curve(None, v, along.subs(t, s))


def _slopes(root: Expr, e: Expr, values: dict[Symbol, Expr], p: Symbol) -> list[Expr]:
    """root, a solution y' of e = 0, and the other one where e with the
    values is quadratic in y' = p.

    >>> from sympy import sqrt, symbols
    >>> x, p, z = symbols("x p z", positive=True)
    >>> _slopes(sqrt(z) + x, (p - x) ** 2 - z, {}, p), _slopes(z, p - z, {}, p)
    ([x + sqrt(z), x - sqrt(z)], [z])
    """
    e = e.subs(values)
    leading = _cancelled(e.diff(p, 2))
    if leading == 0 or leading.has(p):
        return [root]
    return [root, _powers(expand(-2 * e.diff(p).subs(p, 0) / leading - root))]


def _explicit(
    equation: Expr, second: Expr, jet: Jet, constant: Symbol, quadrature: Quadrature
) -> Iterator[tuple[Pair, list[First]]]:
    """(s, z) and (t, S(t), Z(t), dS/dt) for y'' = second.

    >>> from sympy import Function, symbols
    >>> x, y, p, q, C1 = symbols("x y p q C1", positive=True)
    >>> second = Function("f")(y) * p**2
    >>> pair, _ = next(_explicit(q - second, second, (x, y, p, q), C1, lambda e, v: Integral(e, v)))
    >>> pair
    (y, p)
    """
    x, y, p, _ = jet
    names = (Dummy("s", positive=True), Dummy("z", positive=True))
    of_s, of_z = _candidates(equation, second, jet, quadrature)
    pairs = [(s, z) for z in of_z for s in of_s if s != z]
    # s = y': only y' in arbitrary functions, a second-order equation for y(y')
    for pair in (*pairs, (p, y / x), (p, y), (p, x)):
        s, z = pair
        rate = _total(z, jet, second) / _total(s, jet, second)
        if (K := _in_pair(rate, pair, names, jet)) is not None:
            for along in _first(K, names, constant, quadrature):
                yield pair, along


def _of_function(equation: Expr, jet: Jet) -> list[Pair]:
    """The value g(x, y, y') of an arbitrary function f with y'' in it, and
    the equation as g - f.

    >>> from sympy import Function, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> _of_function(p - y * Function("f")(q / y), (x, y, p, q))
    [(p/y, p/y - f(q/y))]
    """
    found = []
    for f in sorted(equation.atoms(AppliedUndef), key=str):
        name = Dummy("f")
        if f.has(jet[3]) and not (rest := equation.xreplace({f: name})).has(jet[3]):
            value = _root(rest, name)
            if value is not None and value.has(*jet[:3]):
                found.append((value, value - f))
    return found


def _implicit(
    equation: Expr, jet: Jet, constant: Symbol, quadrature: Quadrature
) -> Iterator[tuple[Pair, list[First]]]:
    """(s, z) and (t, S(t), Z(t), dS/dt) for an ODE that is not solved for y'':
    a first-order ODE E(s, z, dz/ds) = 0 (contact_solution).

    >>> from sympy import Function, symbols
    >>> x, y, p, q, C1 = symbols("x y p q C1", positive=True)
    >>> f = Function("f")
    >>> pair, (first,) = next(_implicit(x - f(q), (x, y, p, q), C1, lambda e, v: e.integrate(v)))
    >>> pair, first[1].func
    ((x, p), f)
    """
    x, y, p, q = jet
    solved = _of_function(equation, jet)
    values = [value for value, _ in solved]
    if len(solved) == 1:
        # without the factor x of PZ 2.9.5.11
        equation = solved[0][1]
    of_s = [*(v for v in values if not v.has(p)), x, y]
    of_z = [*(v for v in values if v.has(p)), *(_total(v, jet, S.Zero) for v in of_s[:-2])]
    of_z += [p, x * p - y]
    names = (Dummy("s", positive=True), Dummy("z", positive=True))
    rate = Dummy("r", positive=True)
    for s in dict.fromkeys(of_s):
        for z in dict.fromkeys(of_z):
            if not z.has(p):
                continue
            second = (rate * _total(s, jet, S.Zero) - _total(z, jet, S.Zero)) / z.diff(p)
            reduced = _in_pair(_powers(equation.subs(q, second)), (s, z), names, jet)
            if reduced is None:
                continue
            curve = contact_solution(reduced, (*names, rate), constant, quadrature)
            if curve is not None and curve.parameter is not None and curve.relation is None:
                speed = curve.x.diff(curve.parameter).doit()
                yield (s, z), [(curve.parameter, curve.x, curve.y, speed)]


def reduced_solution(
    equation: Expr, jet: Jet, constants: tuple[Symbol, Symbol], quadrature: Quadrature
) -> list[Curve]:
    """The general solution of equation(x, y, y', y'') = 0 by coordinates s, z
    with dz/ds = K(s, z), [] if none are found. Curve.parameter is None for
    the relation Curve.x = Curve.y.

    >>> from sympy import Function, Integral, symbols
    >>> x, y, p, q, C1, C2 = symbols("x y p q C1 C2")
    >>> f = Function("f")
    >>> def integral(e, v):
    ...     r = Symbol("r")
    ...     return Integral(e.subs(v, r), (r, v))
    >>> (found,) = reduced_solution(q - f(y) * p**2, (x, y, p, q), (C1, C2), integral)
    >>> found.parameter, found.x
    (None, x)
    """
    positive = tuple(Dummy(v.name, positive=True) for v in jet)
    back = dict(zip(positive, jet, strict=True))
    equation = equation.subs(dict(zip(jet, positive, strict=True))).doit()
    if not equation.has(positive[3]):
        return []
    second = _root(equation, positive[3])
    first, last = (Dummy(c.name, positive=True) for c in constants)
    back |= {first: constants[0], last: constants[1]}
    if second is None:
        steps = _implicit(equation, positive, first, quadrature)
    else:
        steps = _explicit(equation, second, positive, first, quadrature)
    for pair, along in steps:
        found = [
            curve
            for one in along
            for curve in _second(one, pair, positive, second, last, quadrature)
        ]
        if not found:
            continue
        parameter = None if found[0].parameter is None else Dummy("t")
        back |= {} if parameter is None else {found[0].parameter: parameter}
        return [Curve(parameter, c.x.subs(back), c.y.subs(back)) for c in found]
    return []
