"""Convenience functions"""

import builtins
import heapq
import os
import random
from collections.abc import Callable, Iterable, Sequence
from typing import Any, cast

import sympy as sp
from sympy import (
    Basic,
    Derivative,
    Expr,
    Function,
    Piecewise,
    Subs,
    Symbol,
    cancel,
    default_sort_key,
    ilcm,
    sympify,
)
from sympy.core.function import AppliedUndef
from sympy.solvers.ode.ode import allhints
from sympy.solvers.ode.single import SingleODEProblem, solver_map

__all__ = [
    "lie_derivative_printer",
    "lie_form",
    "ltf",
    "make_infinitesimal",
]


def profile_if_enabled[F: Callable[..., Any]](func: F) -> F:
    """func, wrapped by line_profiler's profile if JANET_PROFILE=true.

    JANET_PROFILE is read when the decorator is applied, i.e. when the
    decorated module is imported: set it before ``import delierium``.

    >>> def f():
    ...     return 1
    >>> profile_if_enabled(f) is f  # JANET_PROFILE not set
    True
    """
    if os.environ.get("JANET_PROFILE", "false").lower() == "true":
        from line_profiler import profile

        return cast(F, profile(func))
    return func


def func_diff(fun: Expr, var: Symbol | Function) -> Expr:
    # simplify=False: SymPy's factor_terms(signsimp(...)) after every higher
    # derivative costs time and is of no use here
    """d fun / d var, var also a function or a derivative (a jet coordinate).

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> func_diff(y.diff(x) ** 2 + x * y, y.diff(x))
    2*Derivative(y(x), x)
    >>> func_diff(x**2 * y, x)
    x**2*Derivative(y(x), x) + 2*x*y(x)
    """
    if var.is_Function or var.is_Derivative:
        d = Symbol("d")
        r = fun.xreplace({var: d}).diff(d, simplify=False).xreplace({d: var})
        r = r.doit(simplify=False)
    else:
        r = Derivative(fun, var).doit(simplify=False)
    return r


def finish_substitution(expr: Basic) -> Basic:
    """Put the points of the Subs in expr back in: Subs(Derivative(X(xi), xi),
    xi, y(x)) becomes Derivative(X(y(x)), y(x)). A Subs whose point is an
    expression, e.g. the derivative of F(y/x), stays: SymPy cannot build a
    derivative with respect to y/x, and differentiates the Subs correctly
    (#36).

    >>> x, xi = Symbol("x"), Symbol("xi")
    >>> y, F = Function("y")(x), Function("F")
    >>> finish_substitution(Subs(Derivative(F(xi), xi), xi, y))
    Derivative(F(y(x)), y(x))
    >>> finish_substitution(Subs(Derivative(F(xi), xi), xi, y / x))
    Subs(Derivative(F(xi), xi), xi, y(x)/x)
    """
    subs = set(expr.atoms(Subs))
    subs_dic = {}
    for s0 in subs:
        bound = s0.bound_symbols
        der = s0.args[0]
        var = s0.args[2]
        if all(v.is_Symbol or isinstance(v, AppliedUndef) for v in var):
            subs_dic[s0] = der.xreplace(dict(zip(bound, var, strict=True)))
    return expr.xreplace(subs_dic)


def ltf(  # pylint: disable=unused-argument
    expr: Basic,
    dep: Sequence[Basic],
    indep: Sequence[Basic],
    infinitesimals: object = None,
    printer: bool = True,
) -> Basic:
    """Lie Traditional Form: expr in the notation of Lie, see lie_form.

    Shows the result (as a formula in Jupyter, as text elsewhere) unless
    printer is False, and returns it. infinitesimals is accepted for
    compatibility and not needed.

    >>> from sympy import diff
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> print(ltf(diff(y, x, 3) + y * diff(y, x, 2), [y], [x], printer=False))
    y*y'' + y'''
    """
    output = lie_form(expr, dep, indep)
    if printer:
        show_output(output)
    return output


def show_output(obj: object) -> None:
    """Rich display in IPython/Jupyter, print everywhere else.

    >>> show_output("Janet basis")
    Janet basis
    """
    if hasattr(builtins, "__IPYTHON__"):
        from IPython.display import display

        display(obj)
    else:
        print(obj)


def make_infinitesimal(v: Basic, *variables: Basic, name: str = "") -> Expr:
    """The function name(*variables); without name, the name of v in the
    other case (x: X, Y: y), or with its first letter swapped if mixed (Phi: phi).

    >>> x = Symbol("x")
    >>> f = Function("f")(x)
    >>> make_infinitesimal(f, f, x, name="phi")
    phi(f(x), x)
    >>> [make_infinitesimal(Symbol(n), x) for n in ("xi", "Y2", "Phi")]
    [XI(x), y2(x), phi(x)]
    """
    if not name:
        n = v.name
        name = n.swapcase() if n.islower() or n.isupper() else n[0].swapcase() + n[1:]
    return Function(name)(*variables)  # pylint: disable=not-callable


def is_jupyter_lab() -> bool:
    """True inside a Jupyter kernel (JupyterLab, Notebook, VS Code), where
    formulas can be displayed; False in a terminal, also in IPython there.

    >>> is_jupyter_lab()
    False
    """
    try:
        from IPython import get_ipython
    except ImportError:
        return False
    shell = get_ipython()
    return shell is not None and type(shell).__name__ == "ZMQInteractiveShell"


def plain_symbol(f: Basic) -> Symbol:
    """The plain symbol for the dependent variable f: u for u(x, t).

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> plain_symbol(Function("u")(x, t))
    u
    """
    return Symbol(f.func.__name__)


def generic_case(e: Expr) -> Expr:
    """e with every Piecewise replaced by its first case: generic values of
    the parameters (a != 0 for dsolve's and integrate's case splits).

    >>> from sympy import Ne, Piecewise, symbols
    >>> x, a = symbols("x a")
    >>> generic_case(Piecewise((x / a, Ne(a, 0)), (x, True)) + 1)
    1 + x/a
    """
    return e.replace(lambda a: isinstance(a, Piecewise), lambda a: a.args[0].expr)


def commensurable_families(
    parts: Iterable[tuple[Basic, Basic, Expr]],
) -> list[tuple[Basic, Expr, list[tuple[Basic, Expr]]]]:
    """The items (atom, key, part) grouped by equal keys and parts that are
    rational multiples of one another (b**n, b**(n/2), b**(-n): key b, parts
    n, n/2, -n). Per family its key, a unit u with every part an integer
    multiple k u, and the atoms with their k.

    >>> from sympy import symbols
    >>> b, n = symbols("b n")
    >>> commensurable_families([(b**n, b, n), (b ** (n / 2), b, n / 2), (b**-n, b, -n)])
    [(b, -n/2, [(b**(-n), 2), (b**(n/2), -1), (b**n, -2)])]
    """
    families: list[tuple[Basic, Expr, list[tuple[Basic, Expr]]]] = []
    for atom, key, part in sorted(parts, key=lambda p: default_sort_key(p[0])):
        for k, reference, members in families:
            if k == key and cancel(part / reference).is_Rational:
                members.append((atom, part))
                break
        else:
            families.append((key, part, [(atom, part)]))
    result = []
    for key, reference, members in families:
        ratios = [cancel(part / reference) for _, part in members]
        unit = reference / ilcm(1, 1, *[r.q for r in ratios])
        result.append((key, unit, [(atom, cancel(part / unit)) for atom, part in members]))
    return result


def random_point(symbols: Iterable[Basic], rng: random.Random) -> dict[Basic, Expr]:
    """Random positive values (1.1 to 9.7) for the symbols.

    >>> from sympy import symbols
    >>> x, t = symbols("x t")
    >>> random_point([x, t], random.Random(0))
    {x: 6, t: 32/5}
    """
    return {s: sympify(rng.randint(11, 97)) / 10 for s in symbols}


def numeric_value(e: Expr, point: dict[Basic, Expr]) -> complex | None:
    """The value of e at the point, None if it is not numeric there (an
    arbitrary function, its derivative: a number replaces the variable of
    differentiation, which SymPy rejects with a ValueError).

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> f = Function("f")(x)
    >>> numeric_value(x**2, {x: 3}), numeric_value(f, {x: 3}), numeric_value(f.diff(x), {x: 3})
    ((9+0j), None, None)
    """
    try:
        return complex(e.xreplace(point).evalf(30))
    # OverflowError: rational powers with large exponents (PZ 4.1.4.1)
    except (TypeError, ValueError, OverflowError):
        return None


# Relative tolerance of the numeric zero tests. numeric_value computes with
# 30 digits, so an expression that is zero comes out far below it, a nonzero
# one far above.
NUMERIC_TOLERANCE = 1e-12


def numerically_zero(value: complex, scale: float = 0.0) -> bool:
    """Whether a value from numeric_value is zero: below NUMERIC_TOLERANCE
    relative to 1 + scale (the size of the terms it came from).

    >>> numerically_zero(1e-20), numerically_zero(1e-3, 1e12), numerically_zero(1e-3)
    (True, True, False)
    """
    return abs(value) <= NUMERIC_TOLERANCE * (1 + scale)


def _function_name(f: Basic) -> str:
    """y for y(x) or the symbol y: the name of a function or symbol.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> _function_name(Function("u")(x)), _function_name(y)
    ('u', 'y')
    """
    if isinstance(f, AppliedUndef):
        return f.func.__name__
    return str(f)


def lie_form(
    expr: Basic | str,
    dependent_vars: Iterable[Basic] = (),
    independent_vars: Iterable[Basic] = (),
) -> Basic:
    """expr in the notation of Lie: derivatives as subscripts, arguments of
    functions omitted.

    Returns an expression in which every derivative and every undefined
    function is a symbol, so that any SymPy printer can print it (str,
    pretty, latex). A dependent variable of a single independent variable,
    y(x), gets primes (y', y'', y''', then y^(4), ...); every other function
    (a dependent variable of several variables, an infinitesimal, a
    coefficient) gets its variables as subscript: u_xy, X_xy. The subscript
    lists the variables in the order of independent_vars, then of
    dependent_vars, then alphabetically. A variable that is a function, as
    y(x) in X(x, y(x)), is written by its name.

    >>> from sympy import diff, sin
    >>> x, t = Symbol("x"), Symbol("t")
    >>> y = Function("y")(x)
    >>> X, Y = Function("X")(x, y), Function("Y")(x, y)
    >>> lie_form(y.diff(x, 3) + y * y.diff(x, 2), [y], [x])
    y*y'' + y'''
    >>> # partial derivatives: X.diff(x, y) would be total, with a term in y'
    >>> lie_form(Derivative(X, x, y) - 3 * Y.diff(y, 2) + y * X.diff(y), [y], [x])
    X_xy + X_y*y - 3*Y_yy
    >>> u = Function("u")(x, t)
    >>> lie_form(u.diff(t) - u.diff(x, 2) + sin(u) * u.diff(x, t), [u], [x, t])
    u_t + u_xt*sin(u) - u_xx
    """
    expr = finish_substitution(sympify(expr))
    dependent_vars = list(dependent_vars)
    names = [_function_name(v) for v in (*independent_vars, *dependent_vars)]
    order = {n: i for i, n in reversed(list(enumerate(names)))}  # first index

    def position(name: str) -> tuple[int, str]:
        return (order[name], "") if name in order else (len(order), name)

    replacements = {}
    for d in expr.atoms(Derivative):
        f = d.expr
        name = _function_name(f)
        if f in dependent_vars and len(f.args) == 1:
            n = sum(k for _, k in d.variable_count)
            replacements[d] = Symbol(name + "'" * n if n <= 3 else f"{name}^({n})")
        else:
            subscript = sorted(
                (_function_name(v) for v, k in d.variable_count for _ in range(k)), key=position
            )
            replacements[d] = Symbol(f"{name}_{''.join(subscript)}")
    expr = expr.xreplace(replacements)
    return expr.xreplace({f: plain_symbol(f) for f in expr.atoms(AppliedUndef)})


def lie_derivative_printer(  # pylint: disable=keyword-arg-before-vararg,unused-argument
    expressions: Basic | Iterable[Basic],
    dependent_vars: Iterable[Basic] = (),
    independent_vars: Iterable[Basic] = (),
    infinitesimals: object = None,
    *args: object,
    output: str | None = None,
    **kwargs: object,
) -> list[str] | None:
    """Print expressions in the notation of Lie, see lie_form.

    output=None prints: in a Jupyter notebook as formulas, in a terminal as
    text. output="text" (one line each, as str), "pretty" (unicode, two
    dimensional) or "latex" returns the strings instead of printing them.
    infinitesimals is accepted for compatibility and not needed: every
    function that is no dependent variable of a single variable is written
    with subscripts.

    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> X, Y = Function("X")(x, y), Function("Y")(x, y)
    >>> e = y * X.diff(y) - 9 * Derivative(X, x, y) + Y.diff(y, 2) / 3 + y.diff(x, 2)
    >>> lie_derivative_printer([e], [y], [x])
    -9*X_xy + X_y*y + Y_yy/3 + y''
    >>> for s in lie_derivative_printer([e], [y], [x], output="latex"):
    ...     print(s)
    - 9 X_{xy} + X_{y} y + \\frac{Y_{yy}}{3} + y''
    >>> print(lie_derivative_printer([Y.diff(y) / x], [y], [x], output="pretty")[0])
    Y_y
    ───
     x
    """
    if isinstance(expressions, Basic):
        expressions = [expressions]
    forms = [lie_form(e, dependent_vars, independent_vars) for e in expressions]
    if output == "text":
        return [str(e) for e in forms]
    if output == "pretty":
        return [sp.pretty(e, use_unicode=True) for e in forms]
    if output == "latex":
        return [sp.latex(e) for e in forms]
    if output is not None:
        raise ValueError(f"output={output!r}, expected None, 'text', 'pretty' or 'latex'")
    if is_jupyter_lab():
        from IPython.display import Math, display

        for e in forms:
            display(Math(sp.latex(e)))
    else:
        for e in forms:
            print(e)
    return None


def grouped_coefficients(expr: Expr, gens: Sequence[Basic]) -> list[Expr]:
    """Poly(expr, *gens).coeffs() of an expanded expr, by grouping its terms
    by their power product in gens (Poly over a domain with all the other
    symbols and functions took most of the time: determining equations,
    the solver's identities); Poly where a term is no monomial in gens.

    >>> a, b, p, q = sp.symbols("a b p q")
    >>> grouped_coefficients(a * p**2 + b * p**2 + a * q + 3, [p, q])
    [a + b, a, 3]
    """
    groups: dict[tuple[int, ...], list[Expr]] = {}
    index = {g: i for i, g in enumerate(gens)}
    for term in sp.Add.make_args(expr):
        exponents = [0] * len(gens)
        rest = []
        for f in sp.Mul.make_args(term):
            base, e = f.as_base_exp()
            if base in index and e.is_Integer and e > 0:
                exponents[index[base]] += int(e)
            elif f.has(*gens):
                return sp.Poly(expr, *gens).coeffs()
            else:
                rest.append(f)
        groups.setdefault(tuple(exponents), []).append(sp.Mul(*rest))
    # Poly's order: the monomials descending in lex
    return [c for c in (sp.Add(*groups[m]) for m in sorted(groups, reverse=True)) if c != 0]


def matching_hints(ode: Expr, func: Expr, hints: Iterable[str]) -> list[str]:
    """[h for h in classify_ode(ode, func) if h in hints], each hint's matcher
    alone: classify_ode tries every solver, the Bessel, hypergeometric and
    factorable ones too, and power series (half the time of Kamke 6.168 in
    the solver). Every hint must be one of SymPy's solver_map. A matcher that
    does not end (undetermined coefficients with x**n, PZ 3.1.2.76) does not
    match.

    >>> x = sp.symbols("x")
    >>> f = sp.Function("f")(x)
    >>> matching_hints(f.diff(x) - f, f, ["separable", "1st_linear", "Bernoulli"])
    ['separable', '1st_linear', 'Bernoulli']
    >>> n = sp.symbols("n")
    >>> hint = "nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients"
    >>> matching_hints(x**2 * x**n * f.diff(x) + x + n * x, f, [hint])
    []
    """
    wanted = set(hints)
    if isinstance(ode, sp.Equality):
        ode = ode.lhs - ode.rhs
    # as classify_ode: one problem for all solvers, without its power series part
    problem = SingleODEProblem(ode, func, func.args[0], prep=True)

    def matches(hint: str) -> bool:
        try:
            return solver_map[hint](problem).matches()
        except RecursionError:
            return False

    return [h for h in allhints if h in wanted and matches(h)]


class PriorityQueue:
    """Items by a key, the lowest first; gt(a, b) says whether key a is
    higher than key b, ties are popped in the order of arrival. For the
    incremental Janet basis (janet_basis, #199).

    >>> q = PriorityQueue(lambda a, b: a > b)
    >>> for item in ["b", "a", "c", "a2"]:
    ...     q.push(item[0], item)
    >>> [q.pop() for _ in range(len(q))], bool(q)
    (['a', 'a2', 'b', 'c'], False)
    """

    def __init__(self, gt: Callable[[Any, Any], bool]) -> None:
        self.heap: list[_Queued] = []
        self.gt = gt
        self.count = 0

    def push(self, key: Any, item: Any) -> None:
        """Queue the item under the key."""
        heapq.heappush(self.heap, _Queued(key, self.count, item, self.gt))
        self.count += 1

    def pop(self) -> Any:
        """The item with the lowest key, removed."""
        return heapq.heappop(self.heap).item

    def __len__(self) -> int:
        return len(self.heap)


class _Queued:
    """An entry of PriorityQueue: ordered by its key, then by arrival.

    >>> _Queued(1, 0, "a", lambda a, b: a > b) < _Queued(1, 1, "b", lambda a, b: a > b)
    True
    """

    __slots__ = ("gt", "item", "key", "n")

    def __init__(self, key: Any, n: int, item: Any, gt: Callable[[Any, Any], bool]) -> None:
        self.key, self.n, self.item, self.gt = key, n, item, gt

    def __lt__(self, other: "_Queued") -> bool:
        if self.key != other.key:
            return bool(self.gt(other.key, self.key))
        return self.n < other.n
