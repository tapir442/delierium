"""Linearization of ODEs by point transformations (#47).

Lyakhov, Gerdt, Michels, *On the algorithmic linearizability of nonlinear
ordinary differential equations*, J. Symb. Comput. 98 (2020), doi:
10.1016/j.jsc.2019.07.004: two tests whether y^(n) + f(x, y, y', ...) = 0
(f rational) is mapped to a linear equation by t = psi(x, y), u = phi(x, y).

* is_linearizable (their LinearizationTest I): from the dimension m of the
  Lie point symmetry algebra and its derived algebra (Mahomed; Lyakhov):
  n = 2 and m = 8; n >= 3 and m = n + 4; n >= 3, m in {n + 1, n + 2} and
  the derived algebra abelian of dimension n.
* linearizing_system (LinearizationTest II): the conditions on phi, psi and
  the coefficients of the Laguerre-Forsyth form u^(n) + a_(n-3) u^(n-3) +
  ... + a_0 u = 0 (u'' = 0 for n = 2), split by the differential Thomas
  decomposition; empty if the ODE is not linearizable. Its simple systems
  give the transformations, and, for an ODE with parameters or arbitrary
  functions, the conditions under which it is linearizable.
* generators_by_linearization: for y'' = F(x, y, y') with the
  8-dimensional algebra of which some generators are known, all 8 from a
  commuting pair X2 = rho X1 (Lie): t = rho and X1(u) = 1 turn the ODE
  into u'' = f(t), whose sl(3) is mapped back (#175).
"""

from collections.abc import Sequence

from sympy import (
    Derivative,
    Dummy,
    Expr,
    Function,
    Matrix,
    Poly,
    S,
    Symbol,
    cancel,
    diff,
    expand,
    fraction,
    integrate,
    ode_order,
    oo,
    simplify,
    solve,
    symbols,
    together,
)
from sympy.core.function import AppliedUndef

from delierium.differential_thomas import DifferentialSystem, differential_thomas_decomposition
from delierium.symmetries import lie_symmetries

__all__ = ["generators_by_linearization", "is_linearizable", "linearizing_system"]


def is_linearizable(ode: Expr, y: Expr, x: Symbol) -> bool:
    """Whether the ODE (= 0) is mapped to a linear one by a point
    transformation, from its Lie point symmetry algebra (Lyakhov et al.,
    Algorithm 1). With parameters or arbitrary functions the answer holds
    for their generic values; linearizing_system gives the special ones.

    >>> from sympy import Function, Symbol
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> is_linearizable(y.diff(x, 2) + y.diff(x) ** 2 / y, y, x)  # u = y**2
    True
    >>> is_linearizable(y.diff(x, 2) - y**2, y, x)
    False
    >>> is_linearizable((y**2).diff(x, 3) + y**2, y, x)  # u''' + u = 0
    True
    """
    n = ode_order(ode, y)
    if n == 1:
        return True  # but finding the transformation means solving the ODE
    m = lie_symmetries(ode, y, x).dimension
    if m == oo:
        raise ValueError(f"infinite symmetry algebra for an ODE of order {n}: {ode}")
    if (n == 2 and m == 8) or (n > 2 and m == n + 4):
        return True
    if n > 2 and m in (n + 1, n + 2):
        # the derived algebra abelian of dimension n (Lyakhov et al., Cor. 4)
        return lie_symmetries(ode, y, x).algebra.derived_series()[1:3] == [n, 0]
    return False


def linearizing_system(ode: Expr, y: Expr, x: Symbol) -> list[DifferentialSystem]:
    """The linearizing differential system of Lyakhov et al. (Algorithm 2)
    split into simple systems: equations and inequations for phi(x, y),
    psi(x, y) and, for order n >= 3, the coefficients a0(x, y), ...,
    a_(n-3)(x, y) of the linear equation u^(n) + a_(n-3) u^(n-3) + ... +
    a0 u = 0 in t = psi, u = phi (u'' = 0 for n = 2); y stands for the
    dependent variable as a symbol. Empty if no point transformation
    linearizes the ODE. The ODE has to be linear in its highest derivative
    and rational; parameters and arbitrary functions of x and y are allowed
    (ranked below phi, psi and the a_k): the systems then contain the
    conditions on them (Lie's conditions for y'' + F3 y'**3 + ... + F0 = 0).
    The functions are ranked with the derivations by x highest, as in
    Lyakhov et al.: the other way round the pseudo-reductions swell beyond
    reach for y'' + F(x) y = 0. Lie's conditions take 1 s, the paper's
    Example 11 (order 4) 27 s.

    y'' + y'**2 / y = 0, linearized by u = y**2, t = x (ψ_x != 0 in the
    second system; the first has the transformations with t a function of
    y alone):

    >>> from sympy import Function, Symbol
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> systems = linearizing_system(y.diff(x, 2) + y.diff(x) ** 2 / y, y, x)
    >>> [s.inequations[-1] for s in systems]
    [Derivative(psi(x, y), y), Derivative(psi(x, y), x)]
    >>> linearizing_system(y.diff(x, 2) - y**2, y, x)
    []
    """
    n = ode_order(ode, y)
    if n < 2:
        raise ValueError(f"order {n}: linearizing_system needs order >= 2")
    Y = Symbol(y.func.__name__)
    p = symbols(f"p1:{n + 1}", cls=Dummy)
    jets = {Derivative(y, (x, k)): p[k - 1] for k in range(n, 0, -1)}
    functions = _arbitrary_functions(ode, y, x, Y)
    numerator = expand(
        fraction(together(ode.xreplace(functions).xreplace(jets).xreplace({y: Y})))[0]
    )
    if Poly(numerator, p[-1]).degree() != 1:
        raise ValueError(f"not linear in the highest derivative: {ode}")
    c = numerator.coeff(p[-1])
    highest = -(numerator - c * p[-1]) / c  # y^(n) = highest
    # pylint: disable=not-callable
    # functions of (y, x): the derivations by x rank above those by y (as in
    # Lyakhov et al.); x first made y'' + F(x) y swell beyond reach
    phi, psi = Function("phi")(Y, x), Function("psi")(Y, x)
    coefficients = [Function(f"a{k}")(Y, x) for k in range(n - 2)]
    # pylint: enable=not-callable

    def total(e: Expr) -> Expr:
        """D_x on functions of x, y, y', ..., y^(n-1)."""
        return (
            diff(e, x)
            + p[0] * diff(e, Y)
            + sum((p[k + 1] * diff(e, p[k]) for k in range(n - 1)), S.Zero)
        )

    # u^(k) in x, y, y', ...: d/dt = (1 / D_x psi) D_x (Lyakhov et al., (17))
    u = [phi]
    for _ in range(n):
        u.append(together(total(u[-1]) / total(psi)))
    linear = u[n] + sum((a * u[k] for k, a in enumerate(coefficients)), S.Zero)
    condition = fraction(together(linear.subs(p[-1], highest)))[0]
    equations = Poly(expand(condition), *p[:-1]).coeffs()
    # a_k is a function of t = psi alone (20)
    equations += [diff(psi, Y) * diff(a, x) - diff(psi, x) * diff(a, Y) for a in coefficients]
    jacobian = diff(phi, x) * diff(psi, Y) - diff(phi, Y) * diff(psi, x)
    lower = list(functions.values())
    systems = differential_thomas_decomposition(
        equations + _constant_in(functions, x, Y),
        [jacobian],
        functions=[phi, psi, *coefficients, *lower],
        ranking=[[phi, psi, *coefficients], lower] if lower else "orderly",
    )
    # back to functions of (x, y)
    back = {f: f.func(x, Y) for f in (phi, psi, *coefficients, *lower)}
    return [
        DifferentialSystem(
            [e.xreplace(back) for e in s.equations], [e.xreplace(back) for e in s.inequations]
        )
        for s in systems
    ]


def _arbitrary_functions(ode: Expr, y: Expr, x: Symbol, Y: Symbol) -> dict[Expr, Expr]:
    """The arbitrary functions of x and y in the ODE, as functions F(Y, x).

    >>> from sympy import Function, Symbol
    >>> x, Y = Symbol("x"), Symbol("y")
    >>> y = Function("y")(x)
    >>> _arbitrary_functions(y.diff(x, 2) + Function("F")(x) * y, y, x, Y)
    {F(x): F(y, x)}
    """
    result = {}
    # sorted: their order is part of the ranking, a set's depends on the hash seed
    for f in sorted(ode.atoms(AppliedUndef), key=str):
        if f == y or f.has(Derivative):
            continue
        if not set(f.args) <= {x, y}:
            raise ValueError(f"{f}: only arbitrary functions of {x} and {y} are allowed")
        result[f] = f.func(Y, x)
    return result


def _constant_in(functions: dict[Expr, Expr], x: Symbol, Y: Symbol) -> list[Expr]:
    """F_y = 0 for an F(x) of the ODE, F_x = 0 for an F(y).

    >>> from sympy import Function, Symbol
    >>> x, Y = Symbol("x"), Symbol("y")
    >>> y = Function("y")(x)
    >>> _constant_in({Function("F")(x): Function("F")(Y, x)}, x, Y)
    [Derivative(F(y, x), y)]
    """
    result = []
    for original, f in functions.items():
        result += [diff(f, Y)] if x in original.args and len(original.args) == 1 else []
        result += [diff(f, x)] if x not in original.args else []
    return result


def generators_by_linearization(
    ode: Expr, y: Expr, x: Symbol, generators: Sequence[Sequence[Expr]]
) -> list[tuple[Expr, Expr]] | None:
    """The 8 generators of a linearizable y'' = F(x, y, y') (ode = 0) from
    some of them (tuples in x and y as a symbol): a commuting pair X1, X2 =
    rho X1 among them (Lie's criterion) gives t = rho and u with X1(u) = 1
    by a quadrature; then the ODE is u'' = f(t), v = u - F(t) with F'' = f
    satisfies v'' = 0, and the sl(3) of v'' = 0 is mapped back to x, y.
    None if there is no such pair or a step fails (X1(u) = 1 not by a
    quadrature in x or y, t = rho not solvable for x or y, u'' depending
    on u').

    Kamke 6.181, x**2 (x + y) y'' = (x y' - y)**2, with (0, x + y) and
    (0, (x + y)/x): t = 1/x, u = log(x + y), u'' = 1/t**2.

    >>> from sympy import Function, Symbol
    >>> x, Y = Symbol("x"), Symbol("y")
    >>> y = Function("y")(x)
    >>> ode = x**2 * (x + y) * y.diff(x, 2) - (x * y.diff(x) - y) ** 2
    >>> len(generators_by_linearization(ode, y, x, [(0, x + Y), (0, (x + Y) / x)]))
    8
    """
    if ode_order(ode, y) != 2:
        return None
    Y = Symbol(y.func.__name__)
    found = _commuting_pair(generators, x, Y)
    if found is None:
        return None
    a, rho = found
    u = _unit(a, x, Y)
    if u is None:
        return None
    T = Dummy("t")
    f = _second_derivative(ode, y, x, rho, u, T)
    if f is None:
        return None
    v = u - integrate(integrate(f, T), T).subs(T, rho)
    return sl3_back(rho, v, x, Y)


def sl3_back(sigma: Expr, rho: Expr, x: Symbol, y: Symbol) -> list[tuple[Expr, Expr]]:
    """The 8 generators of v'' = 0 (u = sigma(x, y), v = rho(x, y)) in x and y.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> sl3_back(y, x, x, y)[:3]
    [(1, 0), (y, 0), (x, 0)]
    """
    t_, v_ = Dummy("t"), Dummy("v")
    sl3 = [(S.Zero, S.One), (S.Zero, t_), (S.Zero, v_), (S.One, S.Zero), (t_, S.Zero),
           (v_, S.Zero), (t_**2, t_ * v_), (t_ * v_, v_**2)]  # fmt: skip
    inverse_jacobian = Matrix(
        [[diff(sigma, x), diff(sigma, y)], [diff(rho, x), diff(rho, y)]]
    ).inv()
    back = []
    for g in sl3:
        c = inverse_jacobian * Matrix([e.subs({t_: sigma, v_: rho}) for e in g])
        back.append((cancel(c[0]), cancel(c[1])))
    return back


def _second_derivative(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    ode: Expr, y: Expr, x: Symbol, rho: Expr, u: Expr, T: Symbol
) -> Expr | None:
    """d^2 u/dt^2 for t = rho on the solutions of ode = 0, as a function of
    T; None if it depends on u' or is not a function of t alone.

    >>> from sympy import Function, Symbol, log
    >>> x, Y, T = Symbol("x"), Symbol("y"), Symbol("T")
    >>> y = Function("y")(x)
    >>> _second_derivative(y.diff(x, 2) - y.diff(x) ** 2 / y, y, x, x, log(Y), T)
    0
    """
    Y = Symbol(y.func.__name__)
    p1, p2 = Dummy("p1"), Dummy("p2")
    flat = ode.subs(Derivative(y, (x, 2)), p2).subs(Derivative(y, x), p1).subs(y, Y)
    roots = solve(flat, p2)
    if len(roots) != 1:
        return None

    def total(e: Expr) -> Expr:
        return diff(e, x) + p1 * diff(e, Y) + roots[0] * diff(e, p1)

    u1 = together(total(u) / total(rho))
    u2 = cancel(together(total(u1) / total(rho)))
    if u2.has(p1):
        return None
    for z in (x, Y):
        inverse = solve(rho - T, z)
        if inverse:
            f = simplify(u2.subs(z, inverse[0]))
            break
    else:
        return None
    if f.has(x, Y):
        return None
    return f


def _commuting_pair(
    generators: Sequence[Sequence[Expr]], x: Symbol, y: Symbol
) -> tuple[tuple[Expr, Expr], Expr] | None:
    """X1 and rho (not constant) with X2 = rho X1 and [X1, X2] = 0.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _commuting_pair([(1, 0), (0, y), (0, y / x)], x, y)
    ((0, y), 1/x)
    """
    vectors = [(S(g[0]), S(g[1])) for g in generators]
    for a in vectors:
        for b in vectors:
            if a is b or simplify(a[0] * b[1] - a[1] * b[0]) != 0:
                continue
            bracket = [
                cancel(
                    a[0] * diff(b[k], x)
                    + a[1] * diff(b[k], y)
                    - b[0] * diff(a[k], x)
                    - b[1] * diff(a[k], y)
                )
                for k in (0, 1)
            ]
            if bracket != [0, 0]:
                continue
            rho = cancel(b[0] / a[0]) if a[0] != 0 else cancel(b[1] / a[1])
            if rho.has(x, y):
                return a, rho
    return None


def _unit(a: tuple[Expr, Expr], x: Symbol, y: Symbol) -> Expr | None:
    """u with X1(u) = 1 by a quadrature in y or x, for X1 = a[0] d/dx + a[1] d/dy.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _unit((x, -x), x, y)
    log(x)
    """
    for c, z in ((a[1], y), (a[0], x)):
        if c == 0:
            continue
        u = integrate(1 / c, z)
        if simplify(a[0] * diff(u, x) + a[1] * diff(u, y) - 1) == 0:
            return u
    return None
