"""Solutions of partial Riccati-like systems in two variables (#13, #23):
Schwarz, Algorithmic Lie Theory for Solving Ordinary Differential Equations,
section 2.x, Theorem 2.25 and (2.58) - (2.60).

z_x = f(z), z_y = g(z) with f, g polynomials of degree at most two in z
(coefficients in x and y; the system coherent): the Riccati equation in one
variable, with the other one as a parameter, is solved for its rational
solutions (SymPy's algorithm of Kovacic type, solve_riccati); the constant
of its general solution is then a function of the other variable, which is
determined by the other equation ((2.60): a Riccati or linear ODE). If the
equation in x has no z**2 term, the roles of x and y are exchanged; if
neither has one, the system is linear.

The second order system (2.58) z_xx + z_x**2 + A1 z_x + A2 = 0, z_y + B1 z_x
+ B2 = 0 is reduced to a first order one for w = z_x.
"""

from sympy import (
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    Mul,
    Poly,
    Symbol,
    cancel,
    dsolve,
    exp,
    expand,
    integrate,
    nan,
    numer,
    oo,
    roots,
    simplify,
    solve,
    sympify,
    together,
    zoo,
)
from sympy.core.function import AppliedUndef
from sympy.polys.polyerrors import PolynomialError
from sympy.solvers.ode.riccati import solve_riccati

__all__ = ["riccati_second_order", "riccati_system"]


def _quadratic(f: Expr, z: Symbol) -> tuple[Expr, Expr, Expr]:
    """The coefficients b0, b1, b2 of f = b0 + b1 z + b2 z**2.

    >>> from sympy import symbols
    >>> x, z = symbols("x z")
    >>> _quadratic(x + z**2 / x, z)
    (x, 0, 1/x)
    """
    p = Poly(sympify(f), z)
    if p.degree() > 2:
        raise ValueError(f"{f} has degree > 2 in {z}")
    return p.coeff_monomial(1), p.coeff_monomial(z), p.coeff_monomial(z**2)


def _solves(candidate: Expr, f: Expr, z: Symbol, x: Symbol) -> bool:
    """Whether z = candidate solves z_x = f(x, z) exactly (simplified to zero).

    >>> from sympy import symbols
    >>> x, z = symbols("x z")
    >>> _solves(1 / x, -(z**2), z, x), _solves(x, -(z**2), z, x)
    (True, False)
    """
    return simplify(together(candidate.diff(x) - f.subs(z, candidate))) == 0


def riccati_system(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    f: Expr, g: Expr, z: Symbol, x: Symbol, y: Symbol, limit: int = 3
) -> list[Expr]:
    """Particular solutions z(x, y) of z_x = f, z_y = g (f, g of degree at most
    two in the symbol z); at most limit of them, [] if none was found (the
    Riccati equations have no rational solution in the variable solved first,
    or the ODE for the constant could not be solved).

    Schwarz, Example 6.10:

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> f = -(z**2) - 2 * x / (x**2 - 2 / y) * z + 2 / y / (x**2 - 2 / y) ** 2
    >>> g = -x / y * z**2 - (2 / (y - 2 / x**2) - 1 / y) * z
    >>> riccati_system(f, g, z, x, y)[0]
    -x*y/(x**2*y - 2)
    """
    f, g = sympify(f), sympify(g)
    if _quadratic(f, z)[2] == 0 and _quadratic(g, z)[2] != 0:
        f, g, x, y = g, f, y, x
    b0, b1, b2 = (cancel(c) for c in _quadratic(f, z))
    if b2 == 0:
        return _linear(f, g, z, x, y)
    known = f.free_symbols | g.free_symbols | {x, y}
    result: list[Expr] = []
    # the general solution (one constant), else the particular ones; checked, as
    # SymPy 1.14 returns a wrong general solution for f' = -f**2 - 1/(4 x**2) (fixed
    # after 1.14 by sympy/sympy@f181c65715)
    for gensol in (True, False):
        for r in _rational_solutions(f, b0, b1, b2, z, x, gensol):
            constants = r.free_symbols - known
            if not constants:
                if _solves(r, g, z, y) and r not in result:
                    result.append(r)
            elif len(constants) == 1:
                result.extend(_constant_of(r, constants.pop(), g, z, y, limit))
        if result:
            break
    return result[:limit]


def _rational_solutions(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    f: Expr, b0: Expr, b1: Expr, b2: Expr, z: Symbol, x: Symbol, gensol: bool
) -> list[Expr]:
    """The solutions of z' = f = b0 + b1 z + b2 z**2 that SymPy finds (rational in x),
    checked. With constant coefficients the roots, for a double root r also
    r - 1/(b2 x):

    >>> from sympy import S, symbols
    >>> x, z = symbols("x z")
    >>> _rational_solutions(1 - z**2, S(1), S(0), S(-1), z, x, False)
    [-1, 1]
    >>> _rational_solutions(-(z**2), S(0), S(0), S(-1), z, x, False)
    [0, 1/x]
    """
    if not any(c.has(x) for c in (b0, b1, b2)):
        # constant coefficients: the roots (SymPy 1.14 fails on symbolic ones); for a
        # double root r also r - 1/(b2 x) (C = 0 in r - 1/(b2 (x + C)))
        rs = solve(b0 + b1 * z + b2 * z**2, z)
        if len(rs) == 1 and b2 != 0:
            rs.append(rs[0] - 1 / (b2 * x))
        return [r for r in rs if _solves(r, f, z, x)]
    t = Function("t")(x)  # pylint: disable=not-callable
    try:
        solutions = solve_riccati(t, x, b0, b1, b2, gensol=gensol)
    except (ValueError, NotImplementedError, IndexError, TypeError, PolynomialError):
        # TypeError: gensol without particular solutions, sympy/sympy#29904;
        # PolynomialError: coefficients with undetermined functions
        solutions = []
    result = [e.rhs for e in solutions if _solves(e.rhs, f, z, x)]
    if not result and not gensol:
        result = _partial_fractions(f, z, x)
    return result


def _partial_fractions(f: Expr, z: Symbol, x: Symbol) -> list[Expr]:
    """Solutions z = c0 + sum of c_i/(x - p_i) of z' = f, the p_i the poles of the
    coefficients: SymPy's solve_riccati misses them when the residues depend on
    parameters (z' = -z**2/2 + (1 - a**2)/(2 x**2): z = (a - 1)/x).

    >>> from sympy import symbols
    >>> x, z, a = symbols("x z a")
    >>> sorted(_partial_fractions(z**2 / 2 + (1 - a**2) / (2 * x**2), z, x), key=str)
    [(-a - 1)/x, (a - 1)/x]
    """
    denominator = Mul(*[cancel(c).as_numer_denom()[1] for c in _quadratic(f, z)])
    try:
        poles = list(roots(Poly(denominator, x)))
    except (PolynomialError, NotImplementedError, KeyError, ZeroDivisionError):  # SymPy
        return []
    if not poles or len(poles) > 3:
        return []
    cs = [Dummy(f"c{k}") for k in range(len(poles) + 1)]
    ansatz = cs[0] + sum(c / (x - p) for c, p in zip(cs[1:], poles, strict=True))
    residual = numer(together(ansatz.diff(x) - f.subs(z, ansatz)))
    try:
        equations = Poly(expand(residual), x).coeffs()
        solutions = solve(equations, cs, dict=True)
    except (PolynomialError, NotImplementedError, KeyError, ZeroDivisionError):  # SymPy
        return []
    result = []
    for sol in solutions:
        candidate = cancel(ansatz.subs(sol))
        if not candidate.free_symbols & set(cs) and _solves(candidate, f, z, x):
            result.append(candidate)
    return result


def _constant_of(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    r: Expr, C: Symbol, g: Expr, z: Symbol, y: Symbol, limit: int
) -> list[Expr]:
    """Solutions r(C(y)) of z_y = g: the special values C = oo, 0 first, then
    the ODE (2.60) for C(y).

    >>> from sympy import S, symbols
    >>> x, y, z, C = symbols("x y z C")
    >>> _constant_of(1 / (x + C), C, -(z**2), z, y, 3)  # C = oo: z = 0
    [0]
    >>> _constant_of(x + C, C, S(1), z, y, 3)  # C' = 1
    [x + y]
    """
    result = []
    e = Dummy("e")
    for special in (cancel(together(r.subs(C, 1 / e))).subs(e, 0), r.subs(C, 0)):
        if special.has(C, zoo, nan, oo):
            continue
        if _solves(special, g, z, y) and special not in result:
            result.append(cancel(special))
    if result:
        return result[:limit]
    K = Function("K")(y)  # pylint: disable=not-callable
    rk = r.subs(C, K)
    ode = numer(together(rk.diff(y) - g.subs(z, rk)))
    k1, k0 = Dummy("k1"), Dummy("k0")
    if Poly(ode.subs(Derivative(K, y), k1).subs(K, k0), k1, k0).coeff_monomial(k1) == 0:
        return []
    try:
        solutions = dsolve(Eq(ode, 0), K)
    except (NotImplementedError, ValueError):
        return []
    for s in solutions if isinstance(solutions, list) else [solutions]:
        Ks = s.rhs.subs({c: 0 for c in s.rhs.free_symbols if c.name.startswith("C")})
        candidate = r.subs(C, Ks)
        if _solves(candidate, g, z, y):
            result.append(candidate)
    return result[:limit]


def _linear(f: Expr, g: Expr, z: Symbol, x: Symbol, y: Symbol) -> list[Expr]:
    """z_x = P z + F, z_y = Q z + G: exp(E) (1 + path integral of exp(-E) (F dx +
    G dy)), E the path integral of P dx + Q dy.

    >>> from sympy import S, symbols
    >>> x, y, z = symbols("x y z")
    >>> _linear(z, z, z, x, y), _linear(z + 1, S(0), z, x, y)
    ([exp(x + y)], [exp(x) - 1])
    """
    F, P, _ = _quadratic(f, z)
    G, Q, b2 = _quadratic(g, z)
    if b2 != 0:
        raise ValueError("not linear")
    E = simplify(path_integral(P, Q, x, y))
    s = exp(E) * (1 + path_integral(simplify(exp(-E) * F), simplify(exp(-E) * G), x, y))
    s = simplify(s)
    return [s] if _solves(s, f, z, x) and _solves(s, g, z, y) else []


def path_integral(P: Expr, Q: Expr, x: Symbol, y: Symbol) -> Expr:
    """A function F with F_x = P, F_y = Q (the form P dx + Q dy is closed).

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> path_integral(2 * x * y, x**2 + 1, x, y)
    x**2*y + y
    """

    def integral(e: Expr, v: Symbol) -> Expr:
        # the heuristic method may not end with an arbitrary function (PZ 3.5.3.37)
        options = {"heurisch": False} if e.atoms(AppliedUndef) else {}
        return integrate(e, v, **options)

    F = integral(P, x)
    return F + integral(simplify(Q - F.diff(y)), y)


def riccati_second_order(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    A1: Expr, A2: Expr, B1: Expr, B2: Expr, x: Symbol, y: Symbol
) -> list[tuple[Expr, Expr]]:
    """Solutions of (2.58) z_xx + z_x**2 + A1 z_x + A2 = 0, z_y + B1 z_x + B2 = 0,
    as the pairs (z_x, z_y) (z itself is their path integral).

    Schwarz, Example 6.11:

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> riccati_second_order(1 / (x + y), -1 / (4 * (x + y) ** 2), 1, 1 / (x + y), x, y)[0]
    (-1/(2*x + 2*y), -1/(2*x + 2*y))
    """
    A1, A2, B1, B2 = (sympify(e) for e in (A1, A2, B1, B2))
    w = Dummy("w")
    f = -(w**2) - A1 * w - A2
    g = -(B1 * f + B1.diff(x) * w + B2.diff(x))
    return [(cancel(s), cancel(-B1 * s - B2)) for s in riccati_system(f, g, w, x, y)]
