"""An ODE as an expression in jet symbols, solved for its highest derivative;
its linear form (used by integration.py and its parts)."""

import random
from cmath import isfinite
from collections.abc import Sequence

from sympy import (
    Add,
    Basic,
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    Poly,
    Pow,
    S,
    Symbol,
    cancel,
    factor,
    solve,
    symbols,
)

from delierium.helpers import (
    numeric_value,
    numerically_zero,
    random_point,
)
from delierium.kernel_factors import not_linear
from delierium.ode_classes import (
    linear_coefficients,
)


def _solve(e: Expr | Eq, z: Basic) -> list[Expr]:
    """The solutions of e = 0 for z by solve. For a polynomial numerator each
    is checked at random points: SymPy 1.14 solves z**3 - a*x*z + x**3 = 0
    wrongly (its preprocessing scales z by x), but not with symbols for the
    coefficients; NotImplementedError if that fails too. Other solutions may
    hold up to a branch (log, roots), which the constants absorb.

    >>> from sympy import symbols
    >>> x, z, a = symbols("x z a")
    >>> _solve(z**2 - x, z)
    [-sqrt(x), sqrt(x)]
    >>> len(_solve(z**3 - a * x * z + x**3, z))
    3
    """
    e = e.lhs - e.rhs if isinstance(e, Eq) else e
    try:
        solutions = solve(e, z)
    # SymPy's _tsolve recurses without end on some fractional powers and
    # compares symbolic exponents (m/2 + 1/2 < m + 1) (#217); flint divides
    # by zero on some polynomials (2.8.3.82)
    except (RecursionError, TypeError, ZeroDivisionError) as error:
        raise NotImplementedError(f"solve failed for {e} = 0") from error
    numerator = cancel(e).as_numer_denom()[0]
    if not numerator.is_polynomial(z) or all(_root(numerator, z, s) for s in solutions):
        return solutions
    coefficients = Poly(numerator, z).all_coeffs()
    k = symbols(f"k0:{len(coefficients)}", cls=Dummy)
    generic = sum(c * z**i for i, c in enumerate(reversed(k)))
    back = dict(zip(k, coefficients, strict=True))
    solutions = [s.xreplace(back) for s in solve(generic, z)]
    if all(_root(numerator, z, s) for s in solutions):
        return solutions
    raise NotImplementedError(f"solve failed for {e} = 0")


def _root(polynomial: Expr, z: Basic, value: Expr) -> bool:
    """Whether value is a root of the polynomial in z, at random points.

    >>> from sympy import symbols
    >>> x, z = symbols("x z")
    >>> _root(z**2 - x**2, z, x), _root(z**2 - x**2, z, 2 * x)
    (True, False)
    """
    rng = random.Random(4)
    variables = sorted(polynomial.free_symbols - {z}, key=str)
    terms = Add.make_args(polynomial.expand().subs(z, value))
    for _ in range(3):
        point = random_point(variables, rng)
        values = [v for term in terms if (v := numeric_value(term, point)) is not None]
        if len(values) < len(terms) or not all(isfinite(v) for v in values):
            continue
        if not numerically_zero(sum(values), max(abs(v) for v in values)):
            return False
    return True


def _jets(ode: Expr, y: Expr, x: Symbol) -> tuple[list[Symbol], Expr]:
    """Jet symbols w_0, ..., w_n and the ODE in them.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> w, ode = _jets(y.diff(x, 2) + y, y, x)
    >>> ode == w[0] + w[2]
    True
    """
    order = max((d.derivative_count for d in ode.atoms(Derivative) if d.expr == y), default=0)
    w = list(symbols(f"w0:{order + 1}", cls=Dummy))
    for k in range(order, 0, -1):
        ode = ode.subs(Derivative(y, (x, k)), w[k])
    return w, ode.subs(y, w[0])


def _equation(ode: Expr | Eq) -> Expr:
    """ode = 0 as an expression.

    >>> from sympy import Eq, symbols
    >>> x = symbols("x")
    >>> _equation(Eq(x, 1))
    x - 1
    """
    return ode.lhs - ode.rhs if isinstance(ode, Eq) else S(ode)


def _solved(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[Expr, list[Symbol], list[Expr]]:
    """The ODE as an expression, its jet symbols w_0, ..., w_n and the
    solutions for w_n.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _, w, branches = _solved(y.diff(x) ** 2 - y, y, x)
    >>> len(w), len(branches)
    (2, 2)
    """
    expression = _equation(ode)
    w, jets = _jets(expression, dependent, independent)
    if len(w) < 2:
        raise ValueError("not a differential equation")
    slope = jets.diff(w[-1])
    if any(not p.exp.is_integer for p in jets.atoms(Pow)) and slope != 0 and not slope.has(w[-1]):
        # solve may not end on (w0*w1)**(3/2) or w1**n in the coefficients (PZ 3.2.4.5, 10)
        branches = [factor(-jets.subs(w[-1], 0) / slope)]
    else:
        branches = _solve(jets, w[-1])
    if not branches:
        raise NotImplementedError(f"{ode} not solved for its highest derivative")
    return expression, w, branches


def _fresh(expression: Expr, names: Sequence[str]) -> list[str]:
    """The names, with a number appended where they occur in expression.

    >>> from sympy import symbols
    >>> r = symbols("r")
    >>> _fresh(r + 1, ["r", "w"])
    ['r1', 'w']
    """
    used = {str(s) for s in expression.free_symbols} | {
        f.func.__name__ for f in expression.atoms(Function)
    }
    result = []
    for name in names:
        candidate, k = name, 0
        while candidate in used:
            k += 1
            candidate = f"{name}{k}"
        result.append(candidate)
    return result


def _linear_form(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[list[Expr], Expr] | None:
    """[a_0 ... a_(n-1)] and R of y^(n) + sum a_k y^(k) = R, n >= 2; None for
    another ODE.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _linear_form(x * y.diff(x, 2) + y - x, y, x)
    ([1/x, 0], 1)
    """
    w, jets = _jets(_equation(ode), dependent, independent)
    slope = jets.diff(w[-1])
    # the time of factor in _solved depends on chance (PZ 2.9.3.19-21 as y**2)
    if slope != 0 and not slope.has(w[-1]) and not_linear(-jets.subs(w[-1], 0) / slope, w[:-1]):
        return None
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return None
    if len(w) < 3 or len(branches) != 1:
        return None
    found = linear_coefficients(branches[0], w[:-1])
    return None if found is None else (list(found[0]), found[1])
