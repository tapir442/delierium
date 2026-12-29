"""What integrate does wrong or never ends on (#218, #276)."""

import random

from sympy import Add, Expr, Integral, Pow, Symbol, exp, integrate, log

from delierium.helpers import NUMERIC_TOLERANCE, random_point


def differentiates_to(F: Expr, f: Expr, t: Symbol) -> bool:
    """Whether F' = f at a random point (positive values), True where either
    has no value there: integrate may return a wrong antiderivative
    depending on SymPy's cache (exp(2 c x - G(x))/(2 c) for exp(2 c x -
    G(x)), PZ 2.1.3.36 in the full test suite only).

    >>> from sympy import exp, symbols
    >>> x, c = symbols("x c", positive=True)
    >>> differentiates_to(exp(c * x) / c, exp(c * x), x)
    True
    >>> differentiates_to(exp(c * x + x**2) / c, exp(c * x + x**2), x)
    False
    >>> differentiates_to(exp(c * x - x**9) / c, exp(c * x - x**9), x)
    False
    """
    point = random_point(sorted(F.free_symbols | f.free_symbols, key=str), random.Random(2))
    # SymPy floats: values like exp(-10**4) underflow as complex numbers,
    # and both sides 0 would accept any F (PZ 2.1.3.36 again)
    try:
        difference = abs((F.diff(t) - f).xreplace(point).evalf(30))
        size = abs(f.xreplace(point).evalf(30))
        if not (difference.is_number and size.is_number):
            return True
        return bool(difference <= NUMERIC_TOLERANCE * size if size != 0 else difference == 0)
    except (TypeError, ValueError):
        return True


def root_of_symbolic_power(g: Expr, t: Symbol) -> bool:
    """Whether g has a root of a sum with t**a written exp(a log(t)), a not a
    number: integrate's heuristic method takes hours there (PZ 3.2.4.17).

    >>> from sympy import exp, log, sqrt, symbols
    >>> t, a = symbols("t a")
    >>> root_of_symbolic_power(1 / sqrt(t * exp(a * log(t)) - 1), t)
    True
    >>> root_of_symbolic_power(1 / sqrt(t * exp(2 * t) - 1), t)
    False
    """
    return any(
        e.args[0].has(log(t)) and e.args[0].free_symbols - {t}
        for root in g.atoms(Pow)
        if not root.exp.is_integer
        for total in root.base.atoms(Add)
        for e in total.atoms(exp)
    )


def elementary_integral(f: Expr, t: Symbol) -> Expr | None:
    """int f dt, None if integrate does not find it.

    >>> from sympy import symbols
    >>> t, a = symbols("t a")
    >>> elementary_integral(t**a, t)
    t**(a + 1)/(a + 1)
    """
    try:
        F = integrate(f, t, conds="none")
    except TypeError:
        # SymPy compares zoo with 0 for b cot(lam x) + c (PZ 5.2.5.37)
        return None
    return None if F.has(Integral) else F
