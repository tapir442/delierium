"""Second-order ODEs with known functions as special cases of ODEs with
arbitrary functions (Polyanin-Zaitsev 2.2-2.8, #276).

y'' = a sinh(y)**n y'**2 + b x**m y' is y'' = f(y) y'**2 + g(x) y' for given f
and g. The equation with f and g is solved by quadratures without the special
form of the functions (constant_arguments, reduced_curves); with_known puts
them back into the solution. Integrals of f and g remain as integrals unless
they are elementary by a simple rule.
"""

from sympy import (
    Add,
    Dummy,
    Expr,
    Function,
    Integral,
    Mul,
    Pow,
    S,
    Symbol,
    exp,
    expand,
    powdenest,
    simplify,
)
from sympy.core.function import UndefinedFunction

# an arbitrary function: its argument in x, y, y' and its known value
type Known = dict[UndefinedFunction, tuple[Expr, Expr]]
type Variables = tuple[Symbol, Symbol, Symbol]


def _named(
    argument: Expr, value: Expr, known: Known, variables: Variables, name: str = "_f"
) -> Expr:
    """value, a function of argument, as c f(argument): with an f of known if
    it differs by a factor c only, else with a new one, added to known.

    >>> from sympy import sinh, symbols
    >>> x, y, p, a = symbols("x y p a", positive=True)
    >>> known = {}
    >>> [_named(y, e, known, (x, y, p)) for e in (sinh(y), a * sinh(y), y**a)]
    [_f0(y), a*_f0(y), _f1(y)]
    """
    for f, (other, old) in known.items():
        if other == argument:
            factor = simplify(value / old)
            if factor.free_symbols.isdisjoint(variables):
                return factor * f(argument)
    f = Function(f"{name}{len(known)}")
    known[f] = (argument, value)
    return f(argument)  # pylint: disable=not-callable


def with_arbitrary(
    second: Expr, variables: Variables, powers: bool = False, name: str = "_f"
) -> tuple[Expr, Known]:
    """second(x, y, y') with its factors in one variable, and its functions
    and powers of one argument, as arbitrary functions; the known values of
    these, called name0, name1, ... Powers of a variable with a rational
    exponent remain unless powers is set.

    >>> from sympy import log, sinh, symbols
    >>> x, y, p, a, n = symbols("x y p a n", positive=True)
    >>> with_arbitrary(a * sinh(y) ** n * p**2 + p / x, (x, y, p))
    (a*p**2*_f0(y) + p/x, {_f0: (y, sinh(y)**n)})
    >>> with_arbitrary(log(x + y) * p, (x, y, p))
    (p*_f0(x + y), {_f0: (x + y, log(x + y))})
    >>> with_arbitrary(p / x**2, (x, y, p), powers=True)
    (p*_f0(x), {_f0: (x, x**(-2))})
    """
    known: Known = {}
    result = S.Zero
    of_variables = set(variables)
    expanded = expand(powdenest(second, force=True), power_base=False, power_exp=False)
    for term in Add.make_args(expanded):
        new, rest = term.as_independent(*variables, as_Add=False)
        single: dict[Symbol, Expr] = {}
        for factor in Mul.make_args(rest):
            inside = [v for v in variables if factor.has(v)]
            if len(inside) == 1:
                single[inside[0]] = single.get(inside[0], S.One) * factor
            elif (
                isinstance(factor, Pow)
                and not factor.exp.is_integer
                and factor.exp.free_symbols.isdisjoint(of_variables)
            ):
                new *= _named(factor.base, factor, known, variables, name)
            elif isinstance(factor, Function) and len(factor.args) == 1:
                new *= _named(factor.args[0], factor, known, variables, name)
            else:
                new *= factor
        for v, value in single.items():
            base, exponent = value.as_base_exp()
            plain = base == v and exponent.is_Rational and (not powers or exponent == 1)
            new *= value if plain else _named(v, value, known, variables, name)
        result += new
    return result, known


def _by_rule(e: Expr) -> Expr:
    """The integrals of c r**k and c exp(k r) in e evaluated, k generic.

    >>> from sympy import symbols
    >>> r, x, a, k = symbols("r x a k", positive=True)
    >>> _by_rule(Integral(a * r**k, (r, x)))
    a*x**(k + 1)/(k + 1)
    >>> _by_rule(Integral(exp(Integral(a, (r, r))), (r, x)))
    exp(a*x)/a
    """

    def value(integral: Expr) -> Expr:
        function, limits = integral.args[0], integral.args[1:]
        if len(limits) != 1 or len(limits[0]) != 2:
            return integral
        r, upper = limits[0]
        c, rest = function.as_independent(r, as_Add=False)
        base, k = rest.as_base_exp()
        if rest == 1:
            return c * upper
        if base == r and not k.has(r) and k != -1:
            return c * upper ** (k + 1) / (k + 1)
        if isinstance(rest, exp) and not (rate := rest.exp.diff(r)).has(r) and rate != 0:
            return c * rest.subs(r, upper) / rate
        return integral

    return e.replace(lambda f: isinstance(f, Integral), value)


def with_known(e: Expr, known: Known) -> Expr:
    """e with the known values of the arbitrary functions.

    >>> from sympy import sinh, symbols
    >>> r, x, y, p, a = symbols("r x y p a", positive=True)
    >>> second, known = with_arbitrary(sinh(a * y) * p, (x, y, p))
    >>> f = second.args[1].func
    >>> with_known(Integral(f(r), (r, x)) + f(x), known)
    sinh(a*x) + Integral(sinh(a*r), (r, x))
    """
    for f, (argument, value) in known.items():
        t = Dummy("t", positive=True)

        def at(z: Expr, argument: Expr = argument, value: Expr = value, t: Symbol = t) -> Expr:
            return value.subs(argument, t).subs(t, z)

        e = e.replace(f, at)
    return _by_rule(e)
