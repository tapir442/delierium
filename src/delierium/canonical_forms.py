"""Transformation of a second order ODE to the canonical form of its
symmetry class (#13): Schwarz, Algorithmic Lie Theory for Solving Ordinary
Differential Equations, chapter 6, from the coefficients of the Janet basis
of the determining equations (Theorems 6.7 - 6.13).

So far: S^2_1 (Theorem 6.7: the generator from the Janet basis, then its
canonical coordinates), S^2_{2,1} (Theorem 6.8: the linear system (6.3)
for sigma, rho by delierium's solver of determining equations; it may not
find the solutions), S^2_{2,2} (Theorem 6.9: closed-form path integrals),
S^2_{3,3}(c) and S^2_{3,4} with a Janet basis of type J3,6 (Theorems
6.12 a), 6.13 a): linear systems for sigma and rho, solved by path
integrals; the alternatives are tried and the result checked), S^2_{3,1}
(Theorem 6.10, J3,6 and J3,7) and S^2_{3,2} (Theorem 6.11 b), c), J3,7 and
J3,6): solutions of partial Riccati systems (delierium.riccati), then
linear systems for sigma. The canonical forms (Theorem 6.4): S^2_1:
v'' + r(u, v') = 0, S^2_{2,1}: v'' + r(v') = 0, S^2_{2,2}: u v'' + r(v') = 0,
S^2_{3,1}: v''(u - v) + 2 v'(v' + a sqrt(v') + 1) = 0, S^2_{3,2}:
v'' v**3 + a = 0, S^2_{3,3}(c): v'' + a v'**((c - 2)/(c - 1)) = 0, S^2_{3,4}:
v'' - a exp(-v') = 0. S^2_8: v'' = 0 (Theorem 6.14, the Riccati system
(6.37) linearized: _projective). Third order: S^3_1, S^3_{2,1}, S^3_{2,2} by
Theorems 6.7 - 6.9; S^3_{4,5} (Theorem 6.31 a), J4,2): v''' + P v' + Q v = 0.
S^3_7: v''' = 0 (Theorem 6.33), S^3_6: v' v''' - 3/2 v''**2 = 0 (Theorem
6.29). Not yet: S^2_{3,2} with J3,4 (Theorem
6.11 a)), the other third order classes.

delierium's Janet basis may be Schwarz's for the equation with x and y
exchanged (its ranking differs); the formulas are then applied with x and y
exchanged, which is again a transformation to canonical form. Errors in the
book: in (6.31) the coefficients of sigma_y and rho_y need the opposite sign
(Example 6.13 with x and y exchanged); (6.30) has an undefined f; in
(6.20) the equation for R_y and B are wrong (_s31_j37). Schwarz names the
coefficients of xi_x in a J3,7 basis a2 (eta) and a3 (xi); with these,
Theorems 6.12 b) and 6.13 b) (J3,7) apply as well.

The coefficients of a Janet basis of type J^(2,2)_{2,3} (Schwarz, Theorem
2.16; z1 = xi, z2 = eta): xi_x + a1 eta + a2 xi, xi_y + b1 eta + b2 xi,
eta_x + c1 eta + c2 xi, eta_y + d1 eta + d2 xi; they are read off the normal
forms of the first derivatives, whatever the term ordering, when xi and eta
are the parametric derivatives.
"""

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING

from more_itertools import unique_everseen
from sympy import (
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    I,
    Integral,
    Matrix,
    Mul,
    Poly,
    Pow,
    Rational,
    Symbol,
    cancel,
    count_ops,
    dsolve,
    exp,
    expand,
    expand_power_base,
    factor,
    factor_terms,
    integrate,
    logcombine,
    nan,
    numer,
    oo,
    pi,
    powdenest,
    powsimp,
    simplify,
    solve,
    sqrt,
    sympify,
    together,
    zoo,
)
from sympy.polys.polyerrors import PolynomialError

from delierium.helpers import numeric_value, numerically_zero
from delierium.invariants import canonical_coordinates
from delierium.lie_algebra import _derivative_key, _normal_forms
from delierium.riccati import path_integral, riccati_second_order, riccati_system

if TYPE_CHECKING:
    from delierium.janet_basis import JanetBasis
    from delierium.symmetries import LieSymmetries

__all__ = ["CanonicalForm", "canonical_form", "path_integral", "transform_ode"]


@dataclass(frozen=True)
class CanonicalForm:
    """The transformation u = sigma(x, y), v = rho(x, y) of an ODE in y(x) to
    the canonical form of its symmetry class, and the transformed equation
    (= 0) in v(u), None if x and y could not be solved for."""

    symmetry_class: str
    sigma: Expr
    rho: Expr
    equation: Expr | None


def canonical_form(ode: Expr, y: Expr, symmetries: "LieSymmetries | None" = None) -> CanonicalForm:
    """The transformation of a second order ODE in y(x) to the canonical form
    of its symmetry class (Schwarz, Theorems 6.7, 6.9, 6.12, 6.13); see the
    module docstring; NotImplementedError for the other classes so far.
    symmetries: the LieSymmetries of ode, if already computed.

    Kamke 6.159 (Schwarz, Example 6.9), class S^2_{2,2}: u v'' + r(v') = 0.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> c = canonical_form(4 * y * y.diff(x, 2) - 3 * y.diff(x) ** 2 - 12 * y**3, y)
    >>> c.symmetry_class, c.sigma, c.rho
    ('S^2_{2,2}', 1/sqrt(y), x)
    >>> c.equation
    2*u*Derivative(v(u), (u, 2)) - 3*(Derivative(v(u), u)**2 - 1)*Derivative(v(u), u)
    """
    from delierium.symmetries import LieSymmetries  # pylint: disable=import-outside-toplevel

    s = symmetries or LieSymmetries(ode, y, y.args[0])
    cls = s.symmetry_class()
    x, ys = s.coordinates
    handlers: dict[str, Callable[[], CanonicalForm]] = {
        "S^2_{3,3}": lambda: _three_parameters(ode, y, s, cls),
        "S^2_{3,4}": lambda: _three_parameters(ode, y, s, cls),
        "S^2_{3,1}": lambda: _riccati_classes(ode, y, s, cls),
        "S^2_{3,2}": lambda: _riccati_classes(ode, y, s, cls),
        "S^2_8": lambda: _projective(ode, y, ys),
        "S^3_{4,5}": lambda: _linear_third_order(ode, y, s),
        "S^3_7": lambda: _seven(ode, y, ys),
        "S^3_6": lambda: _six(ode, y, ys),
        "S^3_{5,1}": lambda: _five(ode, y, ys, cls),
        "S^3_{5,2}": lambda: _five(ode, y, ys, cls),
    }
    if cls in handlers:
        return handlers[cls]()
    # third order: S^3_1, S^3_{2,1}, S^3_{2,2} have the groups of S^2_1, S^2_{2,1},
    # S^2_{2,2}, transformed by Theorems 6.7 - 6.9 (Schwarz, p. 281)
    same = {"S^3_1": "S^2_1", "S^3_{2,1}": "S^2_{2,1}", "S^3_{2,2}": "S^2_{2,2}"}.get(cls, cls)
    if same == "S^2_1":
        generator = _generator_of_dimension_1(s.janet_basis, x, ys)
        (sigma,), rho = canonical_coordinates(generator, [x, ys])
        sigma, rho = _tidy(sigma), _tidy(rho)
    elif same == "S^2_{2,2}":
        sigma, rho = _s22(_coefficients_23(s.janet_basis, x, ys), x, ys)
    elif same == "S^2_{2,1}":
        _, coefficients, (X, Y) = _schwarz_reading(s.janet_basis, x, ys)
        sigma, rho = _s21(coefficients, X, Y)
    else:
        raise NotImplementedError(f"canonical form for {cls}")
    # a degenerate pair is no change of coordinates (rho = 1 from (6.8) before
    # #217): unsolved rather than a wrong solution
    if simplify(sigma.diff(x) * rho.diff(ys) - sigma.diff(ys) * rho.diff(x)) == 0:
        raise NotImplementedError(f"{cls}: sigma = {sigma}, rho = {rho} are not independent")
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    # d/dv is a symmetry of the canonical forms of these classes
    return CanonicalForm(cls, sigma, rho, _transform_ode(ode, y, (sigma, rho), v, ys, True))


def _three_parameters(ode: Expr, y: Expr, s: "LieSymmetries", cls: str) -> CanonicalForm:
    """S^2_{3,3}(c) (Theorem 6.12) and S^2_{3,4} (Theorem 6.13): the
    alternatives of the theorems (and c or 1/c for S^2_{3,3}) are tried until
    the transformed equation has the canonical form v'' + a v'**((c - 2)/(c - 1))
    = 0 or v'' - a exp(-v') = 0."""
    x, ys = s.coordinates
    name, coefficients, (X, Y) = _schwarz_reading(s.janet_basis, x, ys)
    if name not in ("J3,6", "J3,7"):
        raise NotImplementedError(f"canonical form for {cls} with a Janet basis of type {name}")
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    candidates: list[tuple[Expr | None, list[tuple[Expr, Expr]]]]
    if cls == "S^2_{3,3}":
        c0 = s.algebra.type().parameters["c"]  # type: ignore[union-attr]
        s33 = _s33 if name == "J3,6" else _s33_j37
        candidates = [(c, s33(coefficients, c, X, Y)) for c in unique_everseen([c0, 1 / c0])]
    else:
        candidates = [(None, (_s34 if name == "J3,6" else _s34_j37)(coefficients, X, Y))]
    for c, alternatives in candidates:
        for sigma, rho in alternatives:
            if simplify(sigma.diff(x) * rho.diff(ys) - sigma.diff(ys) * rho.diff(x)) == 0:
                continue
            equation = _transform_ode(ode, y, (sigma, rho), v, ys, True)
            if equation is not None and _is_canonical(equation, v, c):
                return CanonicalForm(cls, sigma, rho, equation)
    raise NotImplementedError(
        f"no alternative of Schwarz's theorem gives the canonical form of {cls}"
    )


def transform_ode(ode: Expr | Eq, y: Expr, transformation: tuple[Expr, Expr], v: Expr) -> Expr:
    """The ODE in y(x) after the point transformation u = sigma(x, y), v = rho(x, y)
    (transformation = (sigma, rho), written in x and y(x) or a symbol named like
    y), as an expression (= 0) in v = v(u), solved for the highest derivative
    and without factors free of the derivatives (MathLie's
    CanonicalRepresentation, #192). With canonical coordinates of a
    symmetry the result does not depend on v; back_transform takes its
    solutions back. NotImplementedError if the ODE cannot be solved for its
    highest derivative or the transformation not for x and y.

    Euler's equation in the canonical coordinates of the scaling
    (x, y) -> (lambda x, lambda y):

    >>> from sympy import Function, log, symbols
    >>> x, u = symbols("x u")
    >>> y, v = Function("y")(x), Function("v")(u)
    >>> transform_ode(x**2 * y.diff(x, 2) - x * y.diff(x) + y, y, (log(x), y / x), v)
    Derivative(v(u), (u, 2))

    A Bernoulli equation, linear in v = 1/y:

    >>> transform_ode(y.diff(x) - y - x * y**2, y, (x, 1 / y), v)
    u + v(u) + Derivative(v(u), u)
    """
    if isinstance(ode, Eq):
        ode = ode.lhs - ode.rhs
    ys = Symbol(y.func.__name__)
    sigma, rho = (e.xreplace({y: ys}) for e in transformation)
    result = _transform_ode(ode, y, (sigma, rho), v, ys)
    if result is None:
        raise NotImplementedError(
            f"{ode} not solved for its highest derivative or u = {sigma}, v = {rho} not for x, y"
        )
    return result


def _transform_ode(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    ode: Expr,
    y: Expr,
    transformation: tuple[Expr, Expr],
    v: Expr,
    y_symbol: Symbol | None = None,
    translation: bool = False,
) -> Expr | None:
    """The ode of order n >= 1 (= 0, solved for the highest derivative) in y(x)
    after u = sigma(x, y), v = rho(x, y) (transformation = (sigma, rho), in x and
    a symbol for y: y_symbol, by default named like the function), as an
    expression (= 0) in v = v(u) without factors free of the derivatives. None
    if x and y cannot be solved for. translation: d/dv is a symmetry of the
    result, which is then taken at a regular value of v (SymPy does not always
    cancel the factors exp(c v) otherwise).

    >>> from sympy import Function, symbols
    >>> x, ys, u = symbols("x y u")
    >>> y, v = Function("y")(x), Function("v")(u)
    >>> _transform_ode(y.diff(x, 2) - y.diff(x), y, (ys, x), v)  # x and y exchanged
    Derivative(v(u), u)**2 + Derivative(v(u), (u, 2))
    >>> _transform_ode(y.diff(x, 3), y, (ys, x), v)
    Derivative(v(u), u)*Derivative(v(u), (u, 3)) - 3*Derivative(v(u), (u, 2))**2
    """
    x, u = y.args[0], v.args[0]
    ys = y_symbol or Symbol(y.func.__name__)
    n = max(d.derivative_count for d in ode.atoms(Derivative) if d.expr == y)
    # locally near a generic point: the parameters real, u positive, so that powers
    # like (u**-2)**(5/2) and (exp(c v))**r simplify
    sigma, rho = transformation
    real = {
        a: Dummy(str(a), real=True)
        for a in (ode.free_symbols | sigma.free_symbols | rho.free_symbols) - {x, ys}
    }
    ws = [Dummy(f"w{k}", real=True) for k in range(1, n + 1)]  # v', ..., v^(n)
    highest = _highest_derivative(
        ode.xreplace(real), y, ys, (sigma.xreplace(real), rho.xreplace(real)), ws[:-1]
    )
    if highest is None:
        return None
    expression, (up, vs) = highest
    if translation:
        expression = next(
            e
            for e in (expression.subs(vs, c) for c in (1, 2, -1, Rational(1, 3), 0))
            if not e.has(zoo, nan, oo)
        )
    result = numer(together(ws[-1] - _tidy(expression)))
    result = Mul(*[f for f in Mul.make_args(factor_terms(_tidy(result))) if f.has(*ws)])
    back = {b: a for a, b in real.items()} | {up: u, vs: v}
    return result.xreplace(back).subs({w: Derivative(v, (u, k)) for k, w in enumerate(ws, start=1)})


def _highest_derivative(
    ode: Expr, y: Expr, ys: Symbol, transformation: tuple[Expr, Expr], ws: list[Symbol]
) -> tuple[Expr, tuple[Symbol, Symbol]] | None:
    """v^(n) in u, v and v', ..., v^(n-1) = ws after u = sigma, v = rho, and the
    symbols for u (positive) and v; None if the ode cannot be solved for y^(n) or
    the transformation not for x and y."""
    x, n = y.args[0], len(ws) + 1
    sigma, rho = transformation
    ps = [Dummy(f"p{k}") for k in range(1, n + 1)]  # y', ..., y^(n)
    e = ode
    for k in range(n, 0, -1):
        e = e.subs(Derivative(y, (x, k)), ps[k - 1])
    solved = solve(e, ps[-1], dict=True)
    if not solved:
        return None
    top = solved[0][ps[-1]].subs(y, ys)

    def total(f: Expr) -> Expr:
        lower = sum((ps[k + 1] * f.diff(ps[k]) for k in range(n - 2)), sigma * 0)
        return f.diff(x) + ps[0] * f.diff(ys) + lower + top * f.diff(ps[n - 2])

    d_sigma = total(sigma)
    derivatives = [total(rho) / d_sigma]
    for _ in range(n - 1):
        derivatives.append(total(derivatives[-1]) / d_sigma)
    if n == 1:
        highest = derivatives[0].subs(ps[0], top)
    else:
        # y', ..., y^(n-1) in terms of v', ..., v^(n-1) = ws, one after the other
        inverse = {
            ps[0]: (sigma.diff(x) * ws[0] - rho.diff(x)) / (rho.diff(ys) - sigma.diff(ys) * ws[0])
        }
        for k in range(1, n - 1):
            solved_k = solve(derivatives[k].subs(inverse) - ws[k], ps[k])
            if len(solved_k) != 1:
                return None
            inverse[ps[k]] = solved_k[0]
        highest = derivatives[-1].subs(inverse)
    up, vs = Dummy("u", positive=True), Dummy("v", real=True)
    points = solve([sigma - up, rho - vs], [x, ys], dict=True)
    if not points:
        return None
    return highest.subs(points[0]), (up, vs)


def _tidy(e: Expr) -> Expr:
    """simplify with the variables taken positive (locally, near a generic
    point): exp(-n log(y)) is y**(-n), (u**(-2))**(5/2) is u**(-5).

    >>> from sympy import exp, log, symbols
    >>> y, n = symbols("y n")
    >>> _tidy(exp(-n * log(y)))
    y**(-n)
    """
    e = expand_power_base(powdenest(e, force=True), force=True)
    return powdenest(simplify(powsimp(e, force=True)), force=True)


def _first_order_forms(
    janet: "JanetBasis", coordinates: list[Symbol]
) -> tuple[list[Expr], list[Expr], dict]:
    """The unknown functions xi, eta, the parametric derivatives and the
    normal forms of xi, eta and their first derivatives."""
    functions = list(janet.context.dependent)
    parametric = janet.parametric_derivatives() or []
    keys = [_derivative_key(e, functions, coordinates) for e in parametric]
    return functions, parametric, _normal_forms(janet, keys, [(0, 0), (1, 0), (0, 1)])


def _generator_of_dimension_1(janet: "JanetBasis", x: Symbol, y: Symbol) -> tuple[Expr, Expr]:
    """The generator (xi, eta) of a one-dimensional algebra: the parametric
    derivative p satisfies p_x = P p, p_y = Q p (its normal forms), so
    p = exp(path integral), and xi, eta are multiples of p."""
    functions, parametric, forms = _first_order_forms(janet, [x, y])
    if len(parametric) != 1 or parametric[0] not in functions:
        raise NotImplementedError(f"parametric derivatives {parametric}")
    k = functions.index(parametric[0])
    p = exp(path_integral(forms[k, (1, 0)][0], forms[k, (0, 1)][0], x, y))
    return cancel(forms[0, (0, 0)][0] * p), cancel(forms[1, (0, 0)][0] * p)


def _coefficients_23(janet: "JanetBasis", x: Symbol, y: Symbol) -> dict[str, Expr]:
    """a1, ..., d2 of the J^(2,2)_{2,3} Janet basis (module docstring)."""
    functions, parametric, forms = _first_order_forms(janet, [x, y])
    if len(parametric) != 2 or set(parametric) != set(functions):
        raise NotImplementedError(f"parametric derivatives {parametric}")
    xi, eta = (parametric.index(f) for f in functions)
    result = {}
    derivatives = {"a": (0, (1, 0)), "b": (0, (0, 1)), "c": (1, (1, 0)), "d": (1, (0, 1))}
    for name, key in derivatives.items():
        result[f"{name}1"] = cancel(-forms[key][eta])
        result[f"{name}2"] = cancel(-forms[key][xi])
    return result


def _s22(c: dict[str, Expr], x: Symbol, y: Symbol) -> tuple[Expr, Expr]:
    """sigma, rho of Theorem 6.9: (6.6), and (6.7) if c1 != d2, else (6.8).
    rho1 inside both path integrals: outside the first, Kamke 6.174
    (x d/dx, x log(x) d/dx + y d/dy) got rho1 = 1/x times x = 1 for log(x) (#217)."""
    sigma = exp(path_integral(c["c1"] - c["d2"], c["b2"] - c["a1"], x, y))
    if simplify(c["c1"] - c["d2"]) != 0:
        q = (c["a1"] - c["b2"]) / (c["c1"] - c["d2"])
        rho1 = exp(
            path_integral(q * c["c2"] + c["c1"], q * c["c1"] + c["b2"] - c["a1"] + c["d1"], x, y)
        )
        denominator = c["d2"] - c["c1"]
        first = (c["c2"] / denominator, c["d2"] / denominator)
        second = (c["c2"] / denominator, c["c1"] / denominator)
    else:
        rho1 = exp(path_integral(c["a2"], c["b2"], x, y))
        denominator = c["a1"] - c["b2"]
        first = (c["a1"] / denominator, -c["b1"] / denominator)
        second = (c["b2"] / denominator, c["b1"] / denominator)
    rho = path_integral(rho1 * first[0], rho1 * first[1], x, y) - sigma * path_integral(
        rho1 / sigma * second[0], rho1 / sigma * second[1], x, y
    )
    return _tidy(sigma), _tidy(rho)


# Schwarz's Janet basis types (Appendix B, p. 381; z1 = xi, z2 = eta): the parametric
# derivatives and, for each leading derivative, the coefficient names in the order of
# the parametric derivatives they multiply; a derivative is (function, (order in x, in y))
_Key = tuple[int, tuple[int, int]]
_TYPES: dict[str, tuple[list[_Key], dict[str, tuple[_Key, list[_Key | None] | None]]]] = {
    "J2,3": (
        [(1, (0, 0)), (0, (0, 0))],
        {
            "a": ((0, (1, 0)), [(1, (0, 0)), (0, (0, 0))]),
            "b": ((0, (0, 1)), [(1, (0, 0)), (0, (0, 0))]),
            "c": ((1, (1, 0)), [(1, (0, 0)), (0, (0, 0))]),
            "d": ((1, (0, 1)), [(1, (0, 0)), (0, (0, 0))]),
        },
    ),
    "J3,6": (
        [(0, (1, 0)), (1, (0, 0)), (0, (0, 0))],
        {
            "a": ((0, (0, 1)), None),
            "b": ((1, (1, 0)), None),
            "c": ((1, (0, 1)), None),
            "d": ((0, (2, 0)), None),
        },
    ),
    "J3,7": (
        [(0, (0, 1)), (1, (0, 0)), (0, (0, 0))],
        {
            # xi_x + a2 eta + a3 xi (Schwarz's names: no xi_y term, a1 = 0)
            "a": ((0, (1, 0)), [None, (1, (0, 0)), (0, (0, 0))]),
            "b": ((1, (1, 0)), None),
            "c": ((1, (0, 1)), None),
            "d": ((0, (0, 2)), None),
        },
    ),
    # order four (Appendix B, p. 382; linearizable third order equations): the order
    # of the coefficients is that of Schwarz's terms, None for a missing one
    "J4,2": (
        [(1, (2, 0)), (1, (0, 1)), (1, (1, 0)), (1, (0, 0))],
        {
            "a": ((1, (1, 1)), None),
            "b": ((1, (0, 2)), None),
            "c": ((1, (3, 0)), None),
        },
    ),
}


def _schwarz_reading(
    janet: "JanetBasis", x: Symbol, y: Symbol
) -> tuple[str, dict[str, Expr], tuple[Symbol, Symbol]]:
    """The Janet basis read as one of Schwarz's types (grlex, eta > xi,
    y > x), directly or with x and y (and xi and eta) exchanged, which is
    Schwarz's basis for the equation with x and y exchanged; the type, its
    coefficients and the coordinates (X, Y) in which they are Schwarz's."""
    functions = list(janet.context.dependent)
    parametric = janet.parametric_derivatives() or []
    keys = [_derivative_key(e, functions, [x, y]) for e in parametric]
    for swapped in (False, True):

        def key(
            d: tuple[int, tuple[int, int]], swapped: bool = swapped
        ) -> tuple[int, tuple[int, int]]:
            return (1 - d[0], d[1][::-1]) if swapped else d

        for name, spec in _TYPES.items():
            schwarz_parametric = spec[0]
            equations: dict[str, tuple[_Key, list[_Key | None] | None]] = spec[1]
            if sorted(key(d) for d in schwarz_parametric) != sorted(keys):
                continue
            leaders = [key(leader) for leader, _ in equations.values()]
            forms = _normal_forms(janet, keys, sorted({alpha for _, alpha in leaders}))
            coefficients = {}
            for letter, (leader, order) in equations.items():
                row = forms[key(leader)]
                for k, d in enumerate(order or schwarz_parametric):
                    if d is None:
                        continue
                    coefficients[f"{letter}{k + 1}"] = cancel(-row[keys.index(key(d))])
            return name, coefficients, ((y, x) if swapped else (x, y))
    return "", {}, (x, y)


def _first_order_system(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    P: Expr, Q: Expr, F: Expr, G: Expr, x: Symbol, y: Symbol
) -> Expr:
    """A solution s of s_x = P s + F, s_y = Q s + G (integrable), not zero:
    exp(E) (1 + path integral of exp(-E) (F dx + G dy)), E = path integral of
    P dx + Q dy.

    >>> from sympy import S, symbols
    >>> x, y = symbols("x y")
    >>> _first_order_system(S(1), S(0), S(0), S(0), x, y)
    exp(x)
    >>> _first_order_system(S(0), S(0), S(1), S(1), x, y)
    x + y
    """
    E = _tidy(path_integral(P, Q, x, y))
    if F == 0 and G == 0:
        return exp(E)
    return _tidy(exp(E) * path_integral(_tidy(exp(-E) * F), _tidy(exp(-E) * G), x, y))


def _solve_pair(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    k: Expr, m: Expr, x: Symbol, y: Symbol, inhomogeneous: tuple[Expr, Expr, Expr] | None = None
) -> Expr:
    """A non-constant solution f of f_y = k f_x + beta g_x, f_xx = m f_x + gamma
    g_x (inhomogeneous = (beta, gamma, g), by default 0): s = f_x solves
    s_x = m s + gamma g_x, s_y = (k_x + k m) s + k gamma g_x + (beta g_x)_x, and
    f is the path integral of s dx + (k s + beta g_x) dy.

    >>> from sympy import S, symbols
    >>> x, y = symbols("x y")
    >>> _solve_pair(S(0), S(0), x, y), _solve_pair(S(1), S(0), x, y)  # f_y = k f_x, f_xx = 0
    (x, x + y)
    """
    k, m = sympify(k), sympify(m)
    beta, gamma, g = (sympify(e) for e in (inhomogeneous or (0, 0, 0)))
    gx = g.diff(x)
    s = _first_order_system(
        m, k.diff(x) + k * m, gamma * gx, k * gamma * gx + (beta * gx).diff(x), x, y
    )
    return _tidy(path_integral(s, k * s + beta * gx, x, y))


def _unpack(c: dict[str, Expr], names: str) -> list[Expr]:
    """The coefficients named (separated by blanks).

    >>> _unpack({"a1": 1, "b2": 2}, "b2 a1")
    [2, 1]
    """
    return [c[n] for n in names.split()]


def _s33(c: dict[str, Expr], cc: Expr, x: Symbol, y: Symbol) -> list[tuple[Expr, Expr]]:
    """The alternatives of Theorem 6.12 a) (J3,6) for sigma, rho; x, y may be
    exchanged (_schwarz_reading)."""
    a1, a3, b1, b2, b3, c1, c2, c3, d1 = _unpack(c, "a1 a3 b1 b2 b3 c1 c2 c3 d1")
    result = []
    if simplify(b1) == 0:
        m = a1 * c3 + c2 + a3 / cc
        # (6.25): sigma_x = 0, sigma_yy = m sigma_y;
        # rho_y = -c a1/(c - 1) rho_x, rho_xx = -c c3 rho_x
        result.append((_solve_pair(0, m, y, x), _solve_pair(-cc * a1 / (cc - 1), -cc * c3, x, y)))
        # (6.26): sigma_y = a1/(c - 1) sigma_x, sigma_xx = d1 sigma_x;
        # rho_x = 0, rho_yy = m' rho_y
        m2 = a1 * c3 + c2 + cc * a3
        result.append((_solve_pair(a1 / (cc - 1), d1, x, y), _solve_pair(0, m2, y, x)))
    elif simplify(cc + 1) != 0:
        e = a3 * b1 + c3 - b2
        R = (
            cc**2 * (b1 * (e - a1 * b3) - b3)
            + cc * (b1 * (c1 + 2) * (e - a1 * b3) - (2 * c1 + 1) * b3)
            + (c1 + 1) * (b1 * (e - a1 * b3) - c1 * b3)
        )
        S = (
            cc**3 * b1 * e
            + cc**2 * (b1 * (c1 + 2) * e - (a1 * b1 + 1) * c1 * b3)
            + cc * (b1 * (c1 + 1) * e - (a1 * b1 * c1 + 1) * b3)
        )
        T = b1 * (c1 + a1 * b1 + cc * (cc + 2) * (a1 * b1 + 1))
        # (6.27)
        sigma = _solve_pair((c1 + cc) / ((cc + 1) * b1), -R / T, x, y)
        rho = _solve_pair((cc * c1 + 1) / ((cc + 1) * b1), -S / T, x, y)
        result.append((sigma, rho))
    return result


def _s34(c: dict[str, Expr], x: Symbol, y: Symbol) -> list[tuple[Expr, Expr]]:
    """The alternatives of Theorem 6.13 a) (J3,6) for sigma, rho; R with
    a3 b1 + c3 - b2 for the printed a3 b1 + c3 - 4 as well."""
    a1, a2, a3, b1, b2, b3, c1, c2, c3 = _unpack(c, "a1 a2 a3 b1 b2 b3 c1 c2 c3")
    result = []
    if simplify(b1) != 0 and simplify(c1 + 1) != 0 and simplify(2 * a1 * b1 + c1 + 1) != 0:
        T = 2 * a1 * b1 + c1 + 1
        S = (c1 + 1) * ((a3 * b1 + c3 - b2) * b1 + b3) - (c1 - 3) * a1 * b1 * b3
        for R in (
            (c1 + 1) * (a3 * b1 + c3 - b2) - (c1 - 1) * a1 * b3,
            (c1 + 1) * (a3 * b1 + c3 - 4) - (c1 - 1) * a1 * b3,
        ):
            sigma = _solve_pair(-2 * a1 / (c1 + 1), -R / T, x, y)
            rho = _solve_pair(
                (c1 + 1) / (2 * b1), -R / T, x, y, ((c1 - 1) / (2 * b1), -S / (b1 * T), sigma)
            )
            result.append((sigma, rho))
    elif simplify(b1) != 0:
        # (6.30): sigma_y = 0, sigma_xx = (c3 - b2) sigma_x; rho_y = -sigma_x/b1, ...
        sigma = _solve_pair(0, c3 - b2, x, y)
        rho = _solve_pair(0, -(c3 - b2), x, y, (-1 / b1, -(c3 - b2), sigma))
        result.append((sigma, rho))
    else:
        # (6.31): sigma_x = 0, sigma_yy = m sigma_y; rho_x = -sigma_y/a1, rho_yy = m rho_y +
        # gamma sigma_y; both signs of m and gamma: the printed ones give sigma = log(x)
        # instead of x**2 for Schwarz's Example 6.13 with x and y exchanged
        m = a1 * c3 + a3 - c2
        gamma = a1 * c3 + a3 - a2 / a1
        for sign_m, sign_gamma in ((1, 1), (-1, 1), (-1, -1), (1, -1)):
            sigma = _solve_pair(0, sign_m * m, y, x)
            rho = _solve_pair(0, sign_m * m, y, x, (-1 / a1, sign_gamma * gamma, sigma))
            result.append((sigma, rho))
    return result


def _s33_j37(c: dict[str, Expr], cc: Expr, x: Symbol, y: Symbol) -> list[tuple[Expr, Expr]]:
    """Theorem 6.12 b) (J3,7): (6.28)."""
    a2, a3, c1 = _unpack(c, "a2 a3 c1")
    if simplify(c1) == 0:
        return []
    sigma = _solve_pair((cc + 1) / (cc * c1), -(a2 * c1 - (cc + 1) * a3) / (cc + 1), x, y)
    rho = _solve_pair((cc + 1) / c1, -(a2 * c1 + (cc + 1) * a3) / (cc + 1), x, y)
    return [(sigma, rho)]


def _s34_j37(c: dict[str, Expr], x: Symbol, y: Symbol) -> list[tuple[Expr, Expr]]:
    """Theorem 6.13 b) (J3,7): (6.32), the coefficient of rho_x in the second
    equation for rho with a + (printed without an operator)."""
    a2, a3, c1 = _unpack(c, "a2 a3 c1")
    if simplify(c1) == 0:
        return []
    m = -(a2 * c1 / 2 - a3)
    sigma = _solve_pair(2 / c1, m, x, y)
    rho = _solve_pair(2 / c1, m, x, y, (2 / c1, -a2 * c1 / 2, sigma))
    return [(sigma, rho)]


def _is_canonical(equation: Expr, v: Expr, c: Expr | None) -> bool:
    """Whether equation (= 0) is v'' + a v'**((c - 2)/(c - 1)) = 0 (S^2_{3,3}(c))
    or v'' - a exp(-v') = 0 (c None, S^2_{3,4}) for a constant a.

    >>> from sympy import Function, Rational, S, exp, symbols
    >>> u = symbols("u")
    >>> v = Function("v")(u)
    >>> _is_canonical(v.diff(u, 2) + 3 * v.diff(u) ** Rational(1, 2), v, S(3))
    True
    >>> _is_canonical(v.diff(u, 2) - 2 * exp(-v.diff(u)), v, None)
    True
    >>> _is_canonical(v.diff(u, 2) - u, v, None)
    False
    """
    u = v.args[0]
    w, v2 = Dummy("w", positive=True), Dummy("v2")
    e = equation.subs({Derivative(v, (u, 2)): v2, Derivative(v, u): w})
    if e.has(u) or e.has(v):
        return False
    solved = solve(e, v2)
    if len(solved) != 1:
        return False
    shape = w ** ((c - 2) / (c - 1)) if c is not None else exp(-w)
    ratio = _tidy(solved[0] / shape)
    return not ratio.has(w)


def _s21(c: dict[str, Expr], x: Symbol, y: Symbol) -> tuple[Expr, Expr]:
    """sigma, rho of Theorem 6.8: two independent non-constant solutions of
    (6.3) sigma_xx - c2 sigma_y - a2 sigma_x = sigma_xy - c1 sigma_y - a1 sigma_x
    = sigma_yy - d1 sigma_y - b1 sigma_x = 0 (solutions 1, sigma, rho), by
    delierium's solver of determining equations; NotImplementedError if it
    does not find them."""
    from delierium.solve import (
        solve_determining_equations,  # pylint: disable=import-outside-toplevel
    )

    a1, a2, b1, c1, c2, d1 = _unpack(c, "a1 a2 b1 c1 c2 d1")
    f = Function("sigma")(x, y)  # pylint: disable=not-callable
    fx, fy = f.diff(x), f.diff(y)
    system = [
        f.diff(x, 2) - c2 * fy - a2 * fx,
        f.diff(x, y) - c1 * fy - a1 * fx,
        f.diff(y, 2) - d1 * fy - b1 * fx,
    ]
    solutions = [g[0] for g in solve_determining_equations(system, [f], [x, y], 3)]
    solutions = [g for g in solutions if g.has(x) or g.has(y)]
    for k, sigma in enumerate(solutions):
        for rho in solutions[k + 1 :]:
            if simplify(sigma.diff(x) * rho.diff(y) - sigma.diff(y) * rho.diff(x)) != 0:
                return _tidy(sigma), _tidy(rho)
    raise NotImplementedError(f"no two independent solutions of (6.3) found: {solutions}")


def _riccati_classes(ode: Expr, y: Expr, s: "LieSymmetries", cls: str) -> CanonicalForm:
    """S^2_{3,1} (Theorem 6.10 a), J3,6) and S^2_{3,2} (Theorem 6.11 b), c), J3,7 and
    J3,6): sigma and rho from solutions of partial Riccati systems (riccati.py);
    the alternatives are tried until the transformed equation has the canonical
    form v''(u - v) + 2 v'(v' + a sqrt(v') + 1) = 0 or v'' v**3 + a = 0."""
    x, ys = s.coordinates
    name, coefficients, (X, Y) = _schwarz_reading(s.janet_basis, x, ys)
    alternatives: Iterator[tuple[Expr, Expr]]
    if (cls, name) == ("S^2_{3,1}", "J3,6"):
        alternatives = _s31(coefficients, X, Y)
    elif (cls, name) == ("S^2_{3,1}", "J3,7"):
        alternatives = _s31_j37(coefficients, X, Y)
    elif (cls, name) == ("S^2_{3,2}", "J3,6"):
        alternatives = _s32_j36(coefficients, X, Y)
    elif (cls, name) == ("S^2_{3,2}", "J3,7"):
        alternatives = _s32_j37(coefficients, X, Y)
    else:
        raise NotImplementedError(f"canonical form for {cls} with a Janet basis of type {name}")
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    for sigma, rho in alternatives:
        if simplify(sigma.diff(x) * rho.diff(ys) - sigma.diff(ys) * rho.diff(x)) == 0:
            continue
        equation = _transform_ode(ode, y, (sigma, rho), v, ys)
        if equation is not None and _is_canonical_riccati(equation, v, cls):
            return CanonicalForm(cls, sigma, rho, equation)
    raise NotImplementedError(
        f"no solution of the Riccati system gives the canonical form of {cls}"
    )


def _s31(c: dict[str, Expr], x: Symbol, y: Symbol) -> Iterator[tuple[Expr, Expr]]:
    """The alternatives of Theorem 6.10 a) (J3,6): (6.12) - (6.14) if b1 != 0
    (both signs of z), else (6.15) - (6.17) and (6.18), (6.19)."""
    a1, a3, b1, b2, b3, c2, c3, d2, d3 = _unpack(c, "a1 a3 b1 b2 b3 c2 c3 d2 d3")
    R = Dummy("R")
    if simplify(b1) != 0:
        for z in (sqrt(a1 * b1 + 1), -sqrt(a1 * b1 + 1)):
            P = ((z + 1) * (a1 * b1 + 1) * b3 - z * (a3 * b1 + c3 - b2) * b1) / ((a1 * b1 + 1) * b1)
            Q = (
                b1
                / (4 * z**2)
                * (
                    z**2 * (a3.diff(x) - a1 * d3 - d2)
                    + a3 * (a3 * b1 + 2 * c3 - 3 * b2)
                    - a1 * (c3 - b2) ** 2
                    - a1 * a3 * b1 * b2
                )
            )
            k = (z + 1) / b1
            f = -(R**2) + P * R - Q
            g = -k * R**2 + (k * P + k.diff(x)) * R - (z - 1) / b1 * Q
            for r in riccati_system(f, g, R, x, y):
                sigma = _solve_pair(k, P - 2 * r, x, y)
                yield sigma, _tidy(sigma + sigma.diff(x) / r)
        return
    P = (a3.diff(x) - a1 * d3 - a1 * c3**2 + 2 * a3 * c3 - d2) / 2
    Q = a1 * c3 + c2 - a3
    for r in riccati_system(-P, -(R**2) + Q * R + a1 * P / 2, R, x, y):
        sigma = _solve_pair(0, Q - 2 * r, y, x)
        yield sigma, _tidy(sigma + sigma.diff(y) / r)
    for r in riccati_system(-(R**2) + c3 * R, -a1 * R**2 / 2 + (a1 * c3 - a3) * R - P, R, x, y):
        sigma = _solve_pair(-a1 / 2, c3 - 2 * r, x, y)
        yield sigma, _tidy(sigma + sigma.diff(x) / r)


def _s31_j37(c: dict[str, Expr], x: Symbol, y: Symbol) -> Iterator[tuple[Expr, Expr]]:
    """Theorem 6.10 b) (J3,7), corrected: b1 = -c**2 (both signs of c), alpha =
    a2 c + a3, R = sigma_x/(rho - sigma), S = rho_x/(rho - sigma), B = R S;
    from sigma_y = sigma_x/c, rho_y = -rho_x/c, sigma_xx = (alpha - 2R) sigma_x:
    R_x = -R**2 + alpha R - B, R_y = (-R**2 + alpha R + B)/c - c_x R/c**2 (the
    printed (6.20) has the opposite signs), B_x = 2 a3 B, B_y = 2 a2 B (printed:
    (c_x + a3 c)/c**2 for a2) and, by the integrability of the system for R, B
    is rational (below); rho = sigma + sigma_x/R."""
    a2, a3, b1 = _unpack(c, "a2 a3 b1")
    R = Dummy("R")
    for cc in (sqrt(-b1), -sqrt(-b1)):
        cx = cc.diff(x)
        B = cancel(
            (
                a2 * cc**3 * cc.diff(y)
                + a3 * cc * cx
                + cc**4 * a2.diff(y)
                - cc**3 * a2.diff(x)
                + cc**3 * a3.diff(y)
                - cc**2 * a3.diff(x)
                + cc * cx.diff(x)
                - 2 * cx**2
            )
            / (4 * cc**2)
        )
        alpha = a2 * cc + a3
        f = -(R**2) + alpha * R - B
        g = (-(R**2) + alpha * R + B) / cc - cx * R / cc**2
        for r in riccati_system(f, g, R, x, y):
            sigma = _solve_pair(1 / cc, alpha - 2 * r, x, y)
            yield sigma, _tidy(sigma + sigma.diff(x) / r)


def _s32_j36(c: dict[str, Expr], x: Symbol, y: Symbol) -> Iterator[tuple[Expr, Expr]]:
    """Theorem 6.11 c) (J3,6): (6.24), rho = exp(-R)."""
    a1, a3, b1, b2, b3, c3, d2, d3 = _unpack(c, "a1 a3 b1 b2 b3 c3 d2 d3")
    P = a1 * c3 - a1 * b2 - a3
    if simplify(P) == 0:
        return
    Q = (
        (b1 * a3 + c3 - b2) * (a3.diff(x) - d2)
        + a1 * (c3 - b2) ** 3
        - d3 * P
        + 2 * b3 * P**2
        + a3 * (b2 * c3 - a3 * b1 * b2 - c3**2)
    ) / 4
    for rx, ry in riccati_second_order(a1 * b3, -Q / P, a1, -P / 2, x, y):
        sigma = _solve_pair(-a1, -(2 * rx + a1 * b3), x, y)
        yield sigma, _tidy(exp(-path_integral(rx, ry, x, y)))


def _s32_j37(c: dict[str, Expr], x: Symbol, y: Symbol) -> Iterator[tuple[Expr, Expr]]:
    """Theorem 6.11 b) (J3,7): (6.23), rho = exp(-R) (checked with the canonical
    generators pulled back with sigma_x = 0: a2 = R_xy/R_x, c2 = 2 R_y +
    sigma_yy/sigma_y, c3 = 2 R_x)."""
    a2, c2, c3, d3 = _unpack(c, "a2 c2 c3 d3")
    A2 = -(a2.diff(y) + a2**2 - a2 * c2 - d3) / 4
    for ry, rx in riccati_second_order(-c2, A2, 0, -c3 / 2, y, x):
        sigma = _solve_pair(0, c2 - 2 * ry, y, x)
        yield sigma, _tidy(exp(-path_integral(rx, ry, x, y)))


def _is_canonical_riccati(equation: Expr, v: Expr, cls: str) -> bool:
    """Whether equation (= 0) is v''(u - v) + 2 v'(v' + a sqrt(v') + 1) = 0
    (S^2_{3,1}) or v'' v**3 + a = 0, a != 0 (S^2_{3,2}) for a constant a, which
    may be complex (powers like (1 - y'**2)**(3/2) become powers of -v'): a is
    evaluated at sample points with v' > 1 or with v' < 0 (the parameters of
    the equation fixed)."""
    u = v.args[0]
    w, v2, vs = Dummy("w"), Dummy("v2"), Dummy("v")
    e = equation.subs({Derivative(v, (u, 2)): v2, Derivative(v, u): w}).subs(v, vs)
    solved = solve(e, v2)
    if len(solved) != 1:
        return False
    if cls == "S^2_{3,1}":
        a = (-solved[0] * (u - vs) / (2 * w) - w - 1) / sqrt(w)
    else:
        a = solved[0] * vs**3
    parameters = {p: Rational(37 + 11 * k, 101) for k, p in enumerate(a.free_symbols - {u, vs, w})}
    a = a.xreplace(parameters)
    points = [(Rational(3, 7), Rational(-5, 3)), (Rational(13, 5), Rational(2, 9)), (2, 7)]
    for ws in ((Rational(5, 2), Rational(37, 10), Rational(51, 10)), (-2, Rational(-7, 3), -5)):
        numbers = [
            numeric_value(a, {u: p, vs: q, w: r}) for (p, q), r in zip(points, ws, strict=True)
        ]
        values = [z for z in numbers if z is not None]
        if len(values) < len(numbers):
            continue
        if all(numerically_zero(z - values[0], abs(values[0])) for z in values) and (
            cls == "S^2_{3,1}" or not numerically_zero(values[0])
        ):
            return True
    return False


def _projective(ode: Expr, y: Expr, ys: Symbol) -> CanonicalForm:
    """S^2_8 (Theorem 6.14): y'' + A y'**3 + B y'**2 + C y' + D = 0. With a =
    w_x/w - C/3, b = w_y/w + B/3 the Riccati system (6.37) for a, b becomes a
    linear system for w (_projective_system) with three independent solutions
    w1, w2, w3 (delierium's solver, completed by _reduced_solutions); sigma =
    w2/w1, rho = w3/w1 (Lie: the solutions of (6.36) are ratios of them)
    transform the equation to v'' = 0, which is checked."""
    from delierium.solve import (  # pylint: disable=import-outside-toplevel
        solve_determining_equations,
    )

    x = y.args[0]
    w = Function("w")(x, ys)  # pylint: disable=not-callable
    system = _projective_system(_cubic_coefficients(ode, y, ys), w, x, ys)
    solutions = [g[0] for g in solve_determining_equations(system, [w], [x, ys], 3)]
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    for sigma, rho in _projective_candidates(solutions, system, w, x, ys):
        if simplify(sigma.diff(x) * rho.diff(ys) - sigma.diff(ys) * rho.diff(x)) == 0:
            continue
        equation = _transform_ode(ode, y, (sigma, rho), v, ys)
        if equation is not None and equation.subs(Derivative(v, (u, 2)), 0) == 0:
            return CanonicalForm("S^2_8", sigma, rho, equation)
    raise NotImplementedError(f"no transformation to v'' = 0 from the solutions {solutions}")


def _projective_candidates(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    solutions: list[Expr], system: list[Expr], w: Expr, x: Symbol, y: Symbol
) -> Iterator[tuple[Expr, Expr]]:
    """sigma, rho: ratios w2/w1, w3/w1 of the solutions found, then, for each
    w1, further solutions h of the system for w = w1 h (_reduced_solutions)."""
    for k, w1 in enumerate(solutions):
        ratios = [_tidy(w2 / w1) for w2 in solutions[:k] + solutions[k + 1 :]]
        for m, sigma in enumerate(ratios):
            for rho in ratios[m + 1 :]:
                yield sigma, rho
    for w1 in solutions:
        known = [_tidy(w2 / w1) for w2 in solutions if w2 != w1]
        found = known + [h for h in _reduced_solutions(system, w, w1, x, y) if h not in known]
        pairs = [
            (sigma, rho)
            for m, sigma in enumerate(found)
            for rho in found[m + 1 :]
            if m >= len(known) or rho not in known
        ]
        # the simplest first: the inverse transformation of complicated ones may take long
        yield from sorted(pairs, key=lambda pair: count_ops(pair[0]) + count_ops(pair[1]))


def _reduced_solutions(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    system: list[Expr], w: Expr, w1: Expr, x: Symbol, y: Symbol
) -> list[Expr]:
    """Non-constant solutions h of the system (for w_xx, w_xy, w_yy) with w =
    w1 h: its gradient (p, q) solves p_x = -(al1 p + be1 q), p_y = q_x = -(al2 p +
    be2 q), q_y = -(al3 p + be3 q), so r = q/p solves a partial Riccati system
    (riccati.py); p = exp(path integral), q = r p, h = path integral of p dx + q dy.
    Also with t = p/q for solutions with h_x = 0."""
    h = Function("h")(x, y)  # pylint: disable=not-callable

    def row(equation: Expr, second: Expr) -> tuple[Expr, Expr]:
        e = expand(equation.subs(w, w1 * h).doit())
        lead = e.coeff(second)
        return cancel(e.coeff(h.diff(x)) / lead), cancel(e.coeff(h.diff(y)) / lead)

    al1, be1 = row(system[0], h.diff(x, 2))
    al2, be2 = row(system[1], h.diff(x, y))
    al3, be3 = row(system[2], h.diff(y, 2))
    z = Dummy("z")
    result = []
    for r in riccati_system(
        be1 * z**2 + (al1 - be2) * z - al2, be2 * z**2 + (al2 - be3) * z - al3, z, x, y
    ):
        p = exp(_tidy(path_integral(-(al1 + be1 * r), -(al2 + be2 * r), x, y)))
        result.append(_tidy(path_integral(_tidy(p), _tidy(r * p), x, y)))
    for t in riccati_system(
        -al2 * z**2 + (al1 - be2) * z + be1, -al3 * z**2 + (al2 - be3) * z + be2, z, x, y
    ):
        q = exp(_tidy(path_integral(-(al2 * t + be2), -(al3 * t + be3), x, y)))
        result.append(_tidy(path_integral(_tidy(t * q), _tidy(q), x, y)))
    return [e for e in unique_everseen(result) if e.has(x, y) and not e.has(Integral)]


def _cubic_coefficients(ode: Expr, y: Expr, ys: Symbol) -> list[Expr]:
    """A, B, C, D of y'' + A y'**3 + B y'**2 + C y' + D = 0 (in x and ys).

    >>> from sympy import Function, symbols
    >>> x, ys = symbols("x y")
    >>> y = Function("y")(x)
    >>> _cubic_coefficients(x * y.diff(x, 2) + y.diff(x) ** 3 - y, y, ys)
    [1/x, 0, 0, -y/x]
    """
    x, p = y.args[0], Dummy("p")
    solved = solve(ode, Derivative(y, (x, 2)))
    if len(solved) != 1:
        raise NotImplementedError("the equation is not linear in y''")
    numerator, denominator = together(
        solved[0].subs(Derivative(y, x), p).subs(y, ys)
    ).as_numer_denom()
    cubic = Poly(-numerator, p)
    if cubic.degree() > 3 or denominator.has(p):
        raise NotImplementedError("y'' is not a cubic polynomial in y'")
    return [cancel(cubic.coeff_monomial(p**k) / denominator) for k in (3, 2, 1, 0)]


def _projective_system(coefficients: list[Expr], w: Expr, x: Symbol, y: Symbol) -> list[Expr]:
    """(6.37) for a = w_x/w - C/3, b = w_y/w + B/3, times w (numerators)."""
    A, B, C, D = coefficients
    P, Q = C / 3, -B / 3
    wx, wy = w.diff(x), w.diff(y)
    system = [
        w.diff(x, 2)
        - 2 * P * wx
        + (P**2 - P.diff(x)) * w
        + C * (wx - P * w)
        - D * (wy - Q * w)
        + (D.diff(y) + B * D) * w,
        w.diff(x, y)
        - Q * wx
        - P * wy
        + (P * Q - P.diff(y) - B.diff(x) / 3 + 2 * C.diff(y) / 3 + A * D) * w,
        w.diff(y, 2)
        - 2 * Q * wy
        + (Q**2 - Q.diff(y)) * w
        - B * (wy - Q * w)
        + A * (wx - P * w)
        + (A * C - A.diff(x)) * w,
    ]
    return [numer(together(e)) for e in system]


def _linear_third_order(ode: Expr, y: Expr, s: "LieSymmetries") -> CanonicalForm:
    """S^3_{4,5} (Theorem 6.31 a), J4,2; b) is a) with x and y exchanged):
    sigma = x (any function of x is allowed), A and B by (6.75), rho_y by the
    first two equations of (6.74), rho = its integral + h(x) with h a solution
    of the third one (0 if possible: a particular solution is needed if the
    equation is inhomogeneous). In the third equation of (6.74) the coefficient
    of rho_x needs the opposite sign (for sigma = x: Kamke 3.7, 3.33). The
    canonical form v''' + P(u) v' + Q(u) v = 0 is checked."""
    x, ys = s.coordinates
    name, c, (X, Y) = _schwarz_reading(s.janet_basis, x, ys)
    if name != "J4,2":
        raise NotImplementedError(f"canonical form for S^3_{{4,5}} with a Janet basis {name}")
    rho = _s45_rho(c, X, Y)
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    equation = _transform_ode(ode, y, (X, rho), v, ys)
    if equation is None or not _is_linear_normal_form(equation, v):
        raise NotImplementedError(f"no canonical form from sigma = {X}, rho = {rho}: {equation}")
    return CanonicalForm("S^3_{4,5}", X, rho, equation)


def _s45_rho(c: dict[str, Expr], X: Symbol, Y: Symbol) -> Expr:
    """rho of (6.74) for sigma = X (_linear_third_order)."""
    b2, c1, c2, c3, c4 = _unpack(c, "b2 c1 c2 c3 c4")
    A = c3 - c1.diff(X) - c1**2 / 3
    B = (
        c1.diff(X, 2)
        + 2 * c1 * c1.diff(X)
        - 3 * c3.diff(X)
        - 6 * b2 * c2
        + Rational(4, 9) * c1**3
        - 2 * c1 * c3
        + 6 * c4
        + 3 * A.diff(X)
    ) / 6
    m = c1.diff(X) / 2 + c1**2 / 6 - c3 / 2 + 3 * A / 2

    def third(r: Expr) -> Expr:
        return r.diff(X, 3) + c2 * r.diff(Y) + m * r.diff(X) + B * r

    rho = _tidy(integrate(_first_order_system(c1 / 3, b2, 0, 0, X, Y), Y))
    # powers with symbolic exponents: expanded and combined first
    residual = _tidy(powsimp(expand(powsimp(expand(third(rho)), force=True)), force=True))
    if residual != 0:
        if residual.has(Y):
            raise NotImplementedError(f"(6.74) has no solution {rho} + h(x)")
        h = Function("h")(X)  # pylint: disable=not-callable
        try:
            solution = dsolve(third(h) + residual, h)
        except (NotImplementedError, ValueError) as error:
            raise NotImplementedError(f"no particular solution of {third(h) + residual}") from error
        constants = {k: 0 for k in solution.rhs.free_symbols if k.name.startswith("C")}
        rho = _tidy(rho + solution.rhs.subs(constants))
    return rho


def _is_linear_normal_form(equation: Expr, v: Expr) -> bool:
    """Whether equation (= 0) is v''' + P(u) v' + Q(u) v = 0 up to a factor.

    >>> from sympy import Function, symbols
    >>> u = symbols("u")
    >>> v = Function("v")(u)
    >>> _is_linear_normal_form(v.diff(u, 3) + u * v.diff(u) + v, v)
    True
    >>> _is_linear_normal_form(v.diff(u, 3) + v.diff(u, 2), v)
    False
    """
    u = v.args[0]
    ws = [Dummy(f"w{k}") for k in range(4)]
    e = equation
    for k in range(3, 0, -1):
        e = e.subs(Derivative(v, (u, k)), ws[k])
    e = e.subs(v, ws[0])
    try:
        p = Poly(together(e).as_numer_denom()[0], *ws)
    except PolynomialError:
        return False
    return (
        p.total_degree() == 1
        and p.coeff_monomial(1) == 0
        and p.coeff_monomial(ws[2]) == 0
        and p.coeff_monomial(ws[3]) != 0
    )


def _seven(ode: Expr, y: Expr, ys: Symbol) -> CanonicalForm:
    """S^3_7 (Theorem 6.33): v''' = 0. The coefficients of the structure (5.43)
    (case a), sigma_x != 0) or (5.44) (case b), sigma_x = 0) of Theorem 5.18
    give the invariants I1, ..., I7 (J1, ..., J4); S solves the Riccati system
    (6.87) ((6.90)), sigma the linear system (6.88) ((6.90)); rho is a solution
    of the linear system (6.92) (the one in the proof of case b)) besides 1,
    sigma, sigma**2 (delierium's solver instead of the integrals (6.89),
    (6.91)). The result is checked."""
    from delierium.solve import (  # pylint: disable=import-outside-toplevel
        solve_determining_equations,
    )

    x = y.args[0]
    r = Function("r")(x, ys)  # pylint: disable=not-callable
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    for sigma, system, integrated in _seven_systems(
        _third_order_coefficients(ode, y, ys), r, x, ys
    ):
        candidates = [g[0] for g in solve_determining_equations(system, [r], [x, ys], 4)]
        for rho in candidates + ([integrated] if integrated is not None else []):
            if simplify(sigma.diff(x) * rho.diff(ys) - sigma.diff(ys) * rho.diff(x)) == 0:
                continue
            # v''' = 0 allows u -> c u, v -> c v: also without constant factors (powers
            # with symbolic exponents may simplify better, or worse)
            stripped = (
                sigma.as_independent(x, ys, as_Add=False)[1],
                rho.as_independent(x, ys, as_Add=False)[1],
            )
            for pair in unique_everseen([stripped, (sigma, rho)]):
                equation = _transform_ode(ode, y, pair, v, ys)
                if equation is not None and equation.subs(Derivative(v, (u, 3)), 0) == 0:
                    return CanonicalForm("S^3_7", pair[0], pair[1], equation)
    raise NotImplementedError("no transformation to v''' = 0 found")


def _third_order_coefficients(ode: Expr, y: Expr, ys: Symbol) -> tuple[str, dict[str, Expr]]:
    """The case and the coefficients of (5.43), (A0 y' + 1) y''' - 3 A0 y''**2 +
    (A1 y'**2 + A2 y' + A3) y'' + B1 y'**5 + ... + B6 = 0, or of (5.44),
    y' y''' - 3 y''**2 + (A1 y'**2 + A2 y') y'' + B1 y'**5 + ... + B4 y'**2 = 0.

    >>> from sympy import Function, symbols
    >>> x, ys = symbols("x y")
    >>> y = Function("y")(x)
    >>> case, c = _third_order_coefficients(y.diff(x, 3) - y, y, ys)
    >>> case, c["B6"], c["A0"]
    ('a', -y, 0)
    """
    x = y.args[0]
    p1, p2, p3 = Dummy("p1"), Dummy("p2"), Dummy("p3")
    e = ode
    for k, p in ((3, p3), (2, p2), (1, p1)):
        e = e.subs(Derivative(y, (x, k)), p)
    try:
        poly = Poly(expand(numer(together(e.subs(y, ys)))), p3, p2, p1)
    except PolynomialError as error:
        raise NotImplementedError("not polynomial in the derivatives") from error
    lead = Poly(Poly(poly.as_expr(), p3).coeff_monomial(p3), p1)  # (A0 y' + 1) k
    alpha, beta = lead.coeff_monomial(1), lead.coeff_monomial(p1)
    if alpha != 0:
        k, names = alpha, {"A1": p2 * p1**2, "A2": p2 * p1, "A3": p2}
        names |= {f"B{j}": p1 ** (5 - j + 1) for j in range(1, 6)} | {"B6": 1}
        result = {n: cancel(poly.coeff_monomial(m) / k) for n, m in names.items()}
        return "a", result | {"A0": cancel(beta / alpha)}
    k, names = beta, {"A1": p2 * p1**2, "A2": p2 * p1}
    names |= {f"B{j}": p1 ** (6 - j) for j in range(1, 5)}
    return "b", {n: cancel(poly.coeff_monomial(m) / k) for n, m in names.items()}


def _seven_systems(
    coefficients: tuple[str, dict[str, Expr]], r: Expr, x: Symbol, y: Symbol
) -> Iterator[tuple[Expr, list[Expr], Expr | None]]:
    """sigma, the linear system for rho of Theorem 6.33 a) or b) and, in case b),
    a solution rho by integrations (_rho_case_b)."""
    case, c = coefficients
    z = Dummy("z")
    if case == "a":
        A0, A2, A3, B5, B6 = _unpack(c, "A0 A2 A3 B5 B6")
        I1, I4, I5 = A0, A3 / 3, 2 * A0.diff(x) + (A2 - A0 * A3) / 3
        I6 = -A3.diff(x) / 2 + B5 / 2 - A3**2 / 6 - Rational(5, 2) * A0 * B6
        I7 = B6
        f = z**2 / 2 + I6
        g = I1 * z**2 / 2 + I1.diff(x) * z + I1 * I6 + I1.diff(x, 2)
        for S in riccati_system(f, g, z, x, y):
            sigma = _solve_pair(I1, S, x, y)
            q = cancel(sigma.diff(x, 2) / sigma.diff(x))
            system = [
                r.diff(x, y)
                - I1 * r.diff(x, 2)
                - (I4 + q) * r.diff(y)
                + (I1 * I4 - I1.diff(x) + I1 * q) * r.diff(x),
                r.diff(y, 2)
                - I1**2 * r.diff(x, 2)
                - (I1 * I4 + I5 + I1.diff(x) + 2 * I1 * q) * r.diff(y)
                + (I1**2 * I4 + I1 * I5 - I1.diff(y) + 2 * I1**2 * q) * r.diff(x),
                r.diff(x, 3)
                - 3 * q * r.diff(x, 2)
                - I7 * r.diff(y)
                + (I1 * I7 - I6 + Rational(3, 2) * q**2) * r.diff(x),
            ]
            yield sigma, [numer(together(e)) for e in system], None
        return
    yield from _seven_systems_b(c, r, x, y)


def _seven_systems_b(
    c: dict[str, Expr], r: Expr, x: Symbol, y: Symbol
) -> Iterator[tuple[Expr, list[Expr], Expr | None]]:
    """Theorem 6.33 b) for _seven_systems."""
    z = Dummy("z")
    A1, A2, B1, B2 = _unpack(c, "A1 A2 B1 B2")
    J1, J2, J3, J4 = A2 / 3, A1 / 3, -B2 / 2 - A1.diff(y) / 2 - A1**2 / 6, -B1
    for S in riccati_system(0 * z, z**2 / 2 + J3, z, x, y):
        sigma = _solve_pair(0, S, y, x)
        q = cancel(sigma.diff(y, 2) / sigma.diff(y))
        q3 = cancel(sigma.diff(y, 3) / sigma.diff(y))
        system = [
            r.diff(x, 2) - J1 * r.diff(x),
            r.diff(x, y) - (J2 + q) * r.diff(x),
            r.diff(y, 3) - 3 * q * r.diff(y, 2) - (q3 - 3 * q**2) * r.diff(y) - J4 * r.diff(x),
        ]
        integrated = _rho_case_b((J1, J2, J4), sigma, x, y)
        yield sigma, [numer(together(e)) for e in system], integrated


def _rho_case_b(
    invariants: tuple[Expr, Expr, Expr], sigma: Expr, x: Symbol, y: Symbol
) -> Expr | None:
    """rho of Theorem 6.33 b) by the proof's quotient system: rho_x = rho1 =
    exp(path integral of J1 dx + (J2 + sigma_yy/sigma_y) dy) ((6.91) prints J2
    dx; Example 6.39 has J1), rho = integral of rho1 dx + g(y), g a particular
    solution of g''' - 3 q g'' - (q3 - 3 q**2) g' = J4 rho1 - (the same for the
    integral) by variation of the constants with the solutions 1, sigma,
    sigma**2; None if an integral is not elementary."""
    J1, J2, J4 = invariants
    q = cancel(sigma.diff(y, 2) / sigma.diff(y))
    q3 = cancel(sigma.diff(y, 3) / sigma.diff(y))
    rho1 = _tidy(exp(path_integral(J1, J2 + q, x, y)))
    rho = integrate(rho1, x)

    def operator(f: Expr) -> Expr:
        return f.diff(y, 3) - 3 * q * f.diff(y, 2) - (q3 - 3 * q**2) * f.diff(y)

    h = _tidy(J4 * rho1 - operator(rho))
    if h.has(x) or rho.has(Integral):
        return None
    basis = [sigma**0, sigma, sigma**2]
    M = Matrix([[b.diff(y, k) for b in basis] for k in range(3)])
    derivatives = M.LUsolve(Matrix([0, 0, h]))
    g = sum(b * integrate(_tidy(d), y) for b, d in zip(basis, derivatives, strict=True))
    if g.has(Integral):
        return None
    return _tidy(rho + g)


def _six(ode: Expr, y: Expr, ys: Symbol) -> CanonicalForm:
    """S^3_6 (Theorem 6.29): v' v''' - 3/2 v''**2 = 0. The coefficients of the
    structure (5.40) (case a)) or (5.41) (case b)) of Theorem 5.15 give the
    invariants; S and R solve the Riccati systems (6.70), (6.71), (6.72) or
    (6.73), sigma and rho the linear systems there. The alternatives are tried
    and the result checked (with Z = sqrt(A1**2 - 4 A0) imaginary the
    transformation is complex)."""
    x = y.args[0]
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    for sigma, rho in _six_candidates(_six_coefficients(ode, y, ys), x, ys):
        if simplify(sigma.diff(x) * rho.diff(ys) - sigma.diff(ys) * rho.diff(x)) == 0:
            continue
        equation = _transform_ode(ode, y, (sigma, rho), v, ys)
        if equation is not None and _is_schwarzian(equation, v):
            return CanonicalForm("S^3_6", sigma, rho, equation)
    raise NotImplementedError("no transformation to v' v''' - 3/2 v''**2 = 0 found")


def _is_schwarzian(equation: Expr, v: Expr) -> bool:
    """Whether equation (= 0) is v' v''' - 3/2 v''**2 = 0 up to a factor.

    >>> from sympy import Function, symbols
    >>> u = symbols("u")
    >>> v = Function("v")(u)
    >>> _is_schwarzian(2 * v.diff(u) * v.diff(u, 3) - 3 * v.diff(u, 2) ** 2, v)
    True
    """
    u = v.args[0]
    w1, w2 = Dummy("w1", positive=True), Dummy("w2")
    e = equation.subs(Derivative(v, (u, 3)), 3 * w2**2 / (2 * w1))
    return simplify(e.subs(Derivative(v, (u, 2)), w2).subs(Derivative(v, u), w1)) == 0


def _six_coefficients(ode: Expr, y: Expr, ys: Symbol) -> tuple[str, dict[str, Expr]]:
    """The case and the coefficients of (5.40), (A0 y'**2 + A1 y' + 1) y''' - (3 A0 y'
    + 3/2 A1) y''**2 + (A2 y'**3 + ... + A5) y'' + B1 y'**6 + ... + B7 = 0, or of
    (5.41), (A0 y'**2 + y') y''' - (3 A0 y' + 3/2) y''**2 + (A2 y'**3 + A3 y'**2)
    y'' + B1 y'**6 + ... + B5 y'**2 = 0.

    >>> from sympy import Function, symbols
    >>> x, ys = symbols("x y")
    >>> y = Function("y")(x)
    >>> _six_coefficients(2 * y.diff(x) * y.diff(x, 3) - 3 * y.diff(x, 2) ** 2, y, ys)[0]
    'b'
    """
    x = y.args[0]
    p1, p2, p3 = Dummy("p1"), Dummy("p2"), Dummy("p3")
    e = ode
    for k, p in ((3, p3), (2, p2), (1, p1)):
        e = e.subs(Derivative(y, (x, k)), p)
    try:
        poly = Poly(expand(numer(together(e.subs(y, ys)))), p3, p2, p1)
    except PolynomialError as error:
        raise NotImplementedError("not polynomial in the derivatives") from error
    lead = Poly(Poly(poly.as_expr(), p3).coeff_monomial(p3), p1)
    if lead.coeff_monomial(1) != 0:
        k = lead.coeff_monomial(1)
        names = {"A0": p3 * p1**2, "A1": p3 * p1, "A2": p2 * p1**3, "A3": p2 * p1**2}
        names |= {"A4": p2 * p1, "A5": p2} | {f"B{j}": p1 ** (7 - j) for j in range(1, 8)}
        return "a", {n: cancel(poly.coeff_monomial(m) / k) for n, m in names.items()}
    k = lead.coeff_monomial(p1)
    names = {"A0": p3 * p1**2, "A2": p2 * p1**3, "A3": p2 * p1**2}
    names |= {f"B{j}": p1 ** (7 - j) for j in range(1, 6)}
    return "b", {n: cancel(poly.coeff_monomial(m) / k) for n, m in names.items()}


def _six_pair(first: Expr, fourth: Expr, x: Symbol, y: Symbol) -> list[Expr]:
    """Solutions f of (6.70) with I1 = first, I4 = fourth: f_y = I1 f_x, f_xx = S f_x,
    S_x = S**2/2 + I4, S_y = I1 S**2/2 + I1_x S + I1 I4 + I1_xx."""
    z = Dummy("z")
    f = z**2 / 2 + fourth
    g = first * z**2 / 2 + first.diff(x) * z + first * fourth + first.diff(x, 2)
    return [_solve_pair(first, S, x, y) for S in riccati_system(f, g, z, x, y)]


def _six_y(j1: Expr, x: Symbol, y: Symbol) -> list[Expr]:
    """Solutions f of (6.72): f_x = 0, f_yy = S f_y, S_x = 0, S_y = S**2/2 + J1.

    >>> from sympy import S, symbols
    >>> x, y = symbols("x y")
    >>> _six_y(S(0), x, y)  # S = 0 and S = -2/y
    [y, -1/y]
    """
    z = Dummy("z")
    return [_solve_pair(0, S, y, x) for S in riccati_system(0 * z, z**2 / 2 + j1, z, x, y)]


def _six_candidates(
    coefficients: tuple[str, dict[str, Expr]], x: Symbol, y: Symbol
) -> Iterator[tuple[Expr, Expr]]:
    """sigma, rho of Theorem 6.29 a) or b)."""
    case, c = coefficients
    if case == "a":
        A0, A1, B6, B7 = _unpack(c, "A0 A1 B6 B7")
        Z = _tidy(sqrt(A1**2 - 4 * A0))
        sigmas, rhos = (
            _six_pair(
                (A1 + s * Z) / 2,
                B6 / 2 - (3 * A1 - s * Z) * B7 / 2 - Rational(3, 2) * Z.diff(x, 2) / Z,
                x,
                y,
            )
            for s in (1, -1)
        )
        yield from ((sigma, rho) for sigma in sigmas for rho in rhos)
        return
    A0, B3, B5 = _unpack(c, "A0 B3 B5")
    j1 = B3 - 6 * A0**2 * B5 + 6 * A0 * A0.diff(x, 2) - 3 * A0.diff(x) ** 2 + 3 * A0.diff(x, y)
    xs, ys = _six_pair(A0, -B5, x, y), _six_y(j1, x, y)
    yield from ((sigma, rho) for sigma in ys for rho in xs)
    yield from ((sigma, rho) for sigma in xs for rho in ys)


def _five(ode: Expr, y: Expr, ys: Symbol, cls: str) -> CanonicalForm:
    """S^3_{5,1}, S^3_{5,2}(a) for linear equations y''' + p y'' + q y' + r y + f = 0:
    v''' - (a + 1) v'' + a v' = 0 (a = 0 for S^3_{5,1}). Not Theorem 6.32 (its
    coefficient names do not match Appendix B), but the Laguerre-Forsyth
    invariants: the normal form w''' + A w' + B w = 0 (w = (y - y_p) exp(int p/3),
    y_p a particular solution), theta = B - A'/2 of weight three; u = sigma with
    sigma' = (theta/theta0)**(1/3), theta0 that of the canonical form, and a from
    the absolute invariant theta**2/(A - 2 {sigma, x})**3 (degree six in a);
    rho = (y - y_p) exp(int p/3 + (a + 1) sigma/3) sigma'. The result is checked;
    a may be complex (a**2 - a + 1 = 0 if A - 2 {sigma, x} = 0)."""
    x = y.args[0]
    p, q, r, yp = _linear_coefficients(ode, y)
    A = cancel(q - p.diff(x) - p**2 / 3)
    B = cancel(r - p * q / 3 + 2 * p**3 / 27 - p.diff(x, 2) / 3)
    theta = cancel(B - A.diff(x) / 2)
    if theta == 0:
        raise NotImplementedError("theta = 0")
    values = _five_parameters(A, theta, x, ys)
    u = Symbol("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    weight = exp(integrate(p, x) / 3) * (ys - yp)
    for value in sorted(values, key=lambda t: (not t.is_real, count_ops(t))):
        # factored, so that the cube root of (x + 3)**3 is x + 3
        t = factor(cancel(theta / (-(value + 1) * (2 * value - 1) * (value - 2) / 27)))
        for derivative in _cube_roots(t):
            # log(x) - log(x + 3) = u is solved for x as log(x/(x + 3)) = u
            sigma = logcombine(_tidy(integrate(derivative, x)), force=True)
            rho = _tidy(weight * exp((value + 1) * sigma / 3) * derivative)
            try:
                equation = _transform_ode(ode, y, (sigma, rho), v, ys)
            except (NotImplementedError, IndexError):  # IndexError: SymPy
                continue
            if equation is not None and _is_constant_linear(equation, v, value):
                return CanonicalForm(cls, sigma, rho, equation)
    raise NotImplementedError(f"no transformation to v''' - (a + 1) v'' + a v' = 0, a in {values}")


def _five_parameters(A: Expr, theta: Expr, x: Symbol, y: Symbol) -> list[Expr]:
    """The values of a for _five: roots of the degree six equation from the
    absolute invariant theta**2/(A - 2 {sigma, x})**3, sigma' = theta**(1/3), or of
    a**2 - a + 1 if the denominator vanishes.

    >>> from sympy import S, symbols
    >>> x, y = symbols("x y")
    >>> _five_parameters(S(0), S(1), x, y)  # A = 0, theta = 1: the denominator vanishes
    [1/2 - sqrt(3)*I/2, 1/2 + sqrt(3)*I/2]
    """
    m = cancel(theta.diff(x) / (3 * theta))
    K = cancel(A - 2 * (m.diff(x) - m**2 / 2))
    a = Dummy("a")
    if K == 0:
        return solve(a**2 - a + 1, a)
    J = cancel(theta**2 / K**3)
    if J.has(x, y):
        raise NotImplementedError(f"the invariant {J} is not constant")
    return solve(
        -((a + 1) ** 2) * (2 * a - 1) ** 2 * (a - 2) ** 2 - 27 * J * (a**2 - a + 1) ** 3, a
    )


def _cube_roots(t: Expr) -> list[Expr]:
    """The cube roots of t, the real ones first (complex exponents make
    transform_ode slow).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _cube_roots(-27 / x**3)[0]
    -3/x
    """
    root = _tidy(t ** Rational(1, 3))
    candidates = [root, -_tidy((-t) ** Rational(1, 3))]
    candidates += [root * exp(2 * k * pi * I / 3) for k in (1, 2)]
    candidates.sort(key=lambda d: d.has(I) or any(b.base == -1 for b in d.atoms(Pow)))
    return list(unique_everseen(candidates))


def _linear_coefficients(ode: Expr, y: Expr) -> tuple[Expr, Expr, Expr, Expr]:
    """p, q, r of y''' + p y'' + q y' + r y + f = 0 and a particular solution
    (in x, ys) for f != 0; NotImplementedError if the equation is not linear or no
    particular solution is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _linear_coefficients(y.diff(x, 3) + y.diff(x) / x + y, y)
    (0, 1/x, 1, 0)
    """
    x = y.args[0]
    ws = [Dummy(f"w{k}") for k in range(4)]
    e = ode
    for k in (3, 2, 1):
        e = e.subs(Derivative(y, (x, k)), ws[k])
    try:
        poly = Poly(expand(e.subs(y, ws[0])), *ws)
    except PolynomialError as error:
        raise NotImplementedError("not a linear equation") from error
    if poly.total_degree() > 1:
        raise NotImplementedError("not a linear equation")
    c3 = poly.coeff_monomial(ws[3])
    p, q, r = (cancel(poly.coeff_monomial(ws[k]) / c3) for k in (2, 1, 0))
    if poly.coeff_monomial(1) == 0:
        return p, q, r, sympify(0)
    try:
        solution = dsolve(ode, y)
    except (NotImplementedError, ValueError, IndexError) as error:  # IndexError: SymPy
        raise NotImplementedError("no particular solution") from error
    if isinstance(solution, list):
        solution = solution[0]
    yp = solution.rhs.subs({c: 0 for c in solution.rhs.free_symbols if c.name.startswith("C")})
    if yp.has(Integral):
        raise NotImplementedError("no particular solution")
    return p, q, r, yp


def _is_constant_linear(equation: Expr, v: Expr, a: Expr) -> bool:
    """Whether equation (= 0) is v''' - (a + 1) v'' + a v' = 0 up to a factor.

    >>> from sympy import Function, S, symbols
    >>> u = symbols("u")
    >>> v = Function("v")(u)
    >>> _is_constant_linear(2 * (v.diff(u, 3) - 3 * v.diff(u, 2) + 2 * v.diff(u)), v, S(2))
    True
    >>> _is_constant_linear(v.diff(u, 3) - v.diff(u, 2), v, S(2))
    False
    """
    u = v.args[0]
    ws = [Dummy(f"w{k}") for k in range(4)]
    e = equation
    for k in (3, 2, 1):
        e = e.subs(Derivative(v, (u, k)), ws[k])
    try:
        poly = Poly(together(e.subs(v, ws[0])).as_numer_denom()[0], *ws)
    except PolynomialError:
        return False
    lead = poly.coeff_monomial(ws[3])
    if poly.total_degree() != 1 or lead == 0 or poly.coeff_monomial(1) != 0:
        return False
    expected = {ws[2]: -(a + 1), ws[1]: a, ws[0]: 0}
    differences = [poly.coeff_monomial(w) / lead - c for w, c in expected.items()]
    if all(simplify(d) == 0 for d in differences):
        return True
    # nested radicals (complex a) do not simplify: at sample values, numerically
    symbols = sorted(set().union(*(d.free_symbols for d in differences)), key=str)
    for k in range(3):
        values = {z: Rational(7 + 5 * k + 3 * j, 11 + j) for j, z in enumerate(symbols)}
        numbers = [numeric_value(d, values) for d in differences]
        if any(n is None or not numerically_zero(n) for n in numbers):
            return False
    return True
