"""First integrals of second-order ODEs that are quadratic in y' (#155).

For y'' = b2 y'**2 + b1 y' + b0, b_i(x, y), the condition that I = A y'**2 + B y' +
C is constant on the solutions is a linear system of PDEs for A, B, C(x, y):

    A_y + 2 b2 A = 0,                 A_x + B_y + b2 B + 2 b1 A = 0,
    B_x + C_y + b1 B + 2 b0 A = 0,    C_x + b0 B = 0.

Its Janet basis decides, without an ansatz, how many there are. C = 1 is always a
solution. Dimension 2: one integral I, and B/A, A_x/A, A_y/A are read off the
basis. (More than one: the square of an integral linear in y', lambda_symmetries,
or those from a linear ODE of third order, by_derivative.) I belongs to the
lambda-symmetry d/dy with lambda = -I_y/I_y', the null form of the extended
Prelle-Singer method, I_y' = 2 A y' + B to its integrating factor.

The general solution follows by quadratures: I = A (y' + B/(2 A))**2 + V, and
u(x, y), t(x) with u_x/u_y = B/(2 A), u_y/t' = sqrt(A) give I = (du/dt)**2 + V(u),
so

    int du/sqrt(C1 - V(u)) = +-t(x) + C2.

With m = exp(-int b2 dy) and U = int m dy: A = a(x) m**2, u = g(x) U + s(x), t' =
g/sqrt(a), where g'/g and s'/g are the coefficients of m B/(2 A) - U_x, linear in U.
If that is not linear, the ODE may be autonomous (B/A, V free of x, A = 1): then

    int dy/(-B/2 +- sqrt(C1 - V)) = x + C2.

An ODE cubic in y' may be quadratic for x(y): the same with x and y exchanged
(x_of_y).
"""

from __future__ import annotations

from dataclasses import dataclass

from sympy import Add, Dummy, Expr, Function, Integral, S, exp, expand, hyper, meijerg, sqrt

from delierium.coefficients import Coeff, fresh_field
from delierium.contact_curves import _eliminated
from delierium.janet_basis import JanetBasis, LimitExceededError
from delierium.kernel_factors import _vanishes
from delierium.lambda_symmetries import Jet, Quadrature, _in_x, _slopes
from delierium.reduced_curves import _cancelled, _powers, _short
from delierium.remaining_equations import _antiderivative, _without

# seconds for the Janet basis; it takes much less than one where there is an integral
_TIMEOUT = 5.0
# terms of a product of coefficients; less than 2000 for the integrals of the handbook
_MAX_TERMS = 100_000


@dataclass(frozen=True)
class QuadraticIntegral:
    """I = A (y'**2 + b y') + C by b = B/A, the logarithmic derivative of A by x,
    and C_y/A."""

    b: Expr
    by_x: Expr
    c_y: Expr

    def is_energy(self, x: Expr) -> bool:
        """The ODE is autonomous, and so is I.

        >>> from sympy import symbols
        >>> x, y = symbols("x y")
        >>> [QuadraticIntegral(b, S.Zero, y).is_energy(x) for b in (y, x * y)]
        [True, False]
        """
        return self.by_x == 0 and not self.b.has(x) and not self.c_y.has(x)


def _coefficients(second: list[Expr], jet: Jet) -> list[Expr]:
    """The conditions for A, B, C, functions A0, A1, A2 of x and y."""
    x, y, *_ = jet
    b0, b1, b2 = second
    A, B, C = (Function(f"A{k}")(x, y) for k in range(3))  # pylint: disable=not-callable
    return [
        A.diff(y) + 2 * b2 * A,
        A.diff(x) + B.diff(y) + b2 * B + 2 * b1 * A,
        B.diff(x) + C.diff(y) + b1 * B + 2 * b0 * A,
        C.diff(x) + b0 * B,
    ]


def _in_field(b: list[Expr], jet: Jet) -> bool:
    """The coefficients and their derivatives are in the field of the Janet basis:
    the arithmetic with other expressions can take minutes and gigabytes, and no
    timeout stops it (PZ 2.8.6.55).

    >>> from sympy import sqrt, symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> [_in_field([e], (x, y, p, q)) for e in (x**2 / y, sqrt(2) * y)]
    [True, False]
    """
    x, y, *_ = jet
    with fresh_field():
        return all(Coeff(e).is_field for c in b for e in (c, c.diff(x), c.diff(y)))


def quadratic_integral(second: Expr, jet: Jet) -> QuadraticIntegral | None:
    """The first integral of y'' = second quadratic in y' if there is exactly
    one, None otherwise or if the Janet basis takes too long. jet: positive symbols
    for x, y, y', y''.

    >>> from sympy import symbols
    >>> x, y, p, q, k = symbols("x y p q k", positive=True)
    >>> quadratic_integral(p**2 / (2 * y) + 1 / (x * y), (x, y, p, q))
    >>> found = quadratic_integral(y**2 / x**5, (x, y, p, q))
    >>> found.b, found.by_x
    (-2*y/x, 2/x)
    """
    x, y, *_ = jet
    b = _slopes(second, jet)
    if b is None or not _in_field(b, jet):
        return None
    system = [e.doit() for e in _coefficients(b, jet)]
    A, B, C = (Function(f"A{k}")(x, y) for k in range(3))  # pylint: disable=not-callable
    try:
        basis = JanetBasis(system, [C, B, A], [x, y], timeout=_TIMEOUT, max_terms=_MAX_TERMS)
    except (LimitExceededError, NotImplementedError):
        return None
    if basis.rank() != 2:
        return None
    lower = {A.diff(x): None, B: None}
    for lhdp in basis.S:
        e = lhdp.expression()
        for d in lower:
            if e.coeff(d) == 1 and not (rest := e - d).has(B, C) and rest.subs(A, 0) == 0:
                lower[d] = -rest.coeff(A)
    by_x, ratio = lower.values()
    if by_x is None or ratio is None:
        return None
    # C_y = -(B_x + b1 B + 2 b0 A)
    c_y = -(ratio.diff(x) + ratio * by_x + b[1] * ratio + 2 * b[0])
    return QuadraticIntegral(ratio, by_x, c_y)


@dataclass(frozen=True)
class Autonomous:
    """u(x, y), dt/dx and V'(r) with (du/dt)**2 + V(u) constant."""

    u: Expr
    rate: Expr
    force: Expr


def autonomous(
    second: Expr, jet: Jet, found: QuadraticIntegral, r: Dummy, quadrature: Quadrature
) -> Autonomous | None:
    """The coordinates in which the integral is (du/dt)**2 + V(u), V' in the
    positive symbol r; None if u is not linear in U.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> r = Dummy("r", positive=True)
    >>> jet, second = (x, y, p, q), y**2 / x**5
    >>> integral = quadratic_integral(second, jet)
    >>> found = autonomous(second, jet, integral, r, lambda e, v: e.integrate(v))
    >>> found.u, found.rate, found.force.subs(r, x)
    (y/x, x**(-2), -2*x**2)
    """
    x, y, *_ = jet
    b = _slopes(second, jet)
    if b is None:
        return None
    m = _powers(exp(-_antiderivative(b[2], y, quadrature)))
    U = _antiderivative(m, y, quadrature)
    # A = a(x) m**2
    a = _in_x(_short(found.by_x - 2 * m.diff(x) / m), y)
    slope = expand(m * found.b / 2 - U.diff(x))
    c = _in_x(_short(slope.diff(y) / m), y)
    d = None if c is None else _in_x(_short(slope - c * U), y)
    if a is None or c is None or d is None:
        return None
    root = _powers(exp(_antiderivative(a / 2, x, quadrature)))
    g = _powers(exp(_antiderivative(c, x, quadrature)))
    s = quadrature(_powers(expand(d * g)), x) if d != 0 else S.Zero
    u = Add(*(_powers(g * term) for term in Add.make_args(expand(U)))) + s
    A = (root * m) ** 2
    by_y = A * found.c_y - (found.b**2 * A / 4).diff(y)
    force = _of(_powers(by_y / (g * m)), u, r, jet)
    return None if force is None else Autonomous(u, _powers(g / root), force)


def _of(e: Expr, u: Expr, r: Dummy, jet: Jet) -> Expr | None:
    """e(x, y) as a function of r = u(x, y); None if it is none.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> r = Dummy("r", positive=True)
    >>> _of(x**2 * y**2 + 1, x * y, r, (x, y, p, q)).subs(r, p), _of(x, x * y, r, (x, y, p, q))
    (p**2 + 1, None)
    """
    x, y, *_ = jet
    if not _vanishes([(e.diff(x) * u.diff(y)).doit(), -(e.diff(y) * u.diff(x)).doit()]):
        return None
    if (values := _eliminated([u - r], [y])) is None:
        return None
    found = _short(_powers(e.subs(values).doit()))
    if found.has(x):
        found = _cancelled(_without(found, (x,)))
    if found.has(x, y, S.NaN, S.ComplexInfinity):
        return None
    return found if _vanishes([e, -found.subs(r, u)]) else None


def x_of_y(second: Expr, jet: Jet) -> tuple[Expr, Jet]:
    """x'' for the function x(y), and its jet; the same symbol stands for y' and x'.

    >>> from sympy import symbols
    >>> x, y, p, q = symbols("x y p q", positive=True)
    >>> x_of_y(x * p**3 + y * p**2, (x, y, p, q))
    (-p*y - x, (y, x, p, q))
    """
    x, y, p, q = jet
    return expand(-(p**3) * second.subs(p, 1 / p)), (y, x, p, q)


def _root_integral(f: Expr, r: Dummy, quadrature: Quadrature) -> Expr:
    """int f dr, not evaluated where SymPy returns a hypergeometric function.

    >>> from sympy import Rational, symbols
    >>> r = symbols("r", positive=True)
    >>> f = 1 / sqrt(r ** Rational(3, 2) + 1)
    >>> _root_integral(f, r, lambda e, v: e.integrate(v)).func
    <class 'sympy.integrals.integrals.Integral'>
    """
    found = quadrature(f, r)
    if found.has(hyper, meijerg):
        rho = Dummy("rho")
        return Integral(f.subs(r, rho), (rho, r))
    return found


def _by_energy(
    second: Expr,
    jet: Jet,
    found: QuadraticIntegral,
    constants: tuple[Expr, Expr],
    quadrature: Quadrature,
) -> list[tuple[Expr, Expr]]:
    """The two sides for an autonomous ODE with y'**2 + B(y) y' + C(y) constant."""
    x, y, *_ = jet
    b = _slopes(second, jet)
    if b is None or b[2] != 0 or not found.is_energy(x):
        return []
    r, C1 = Dummy("r", positive=True), Dummy("C", positive=True)
    V = quadrature(_short(found.c_y - (found.b**2 / 4).diff(y)), y).subs(y, r)
    half = found.b.subs(y, r) / 2
    return [
        (
            _root_integral(1 / (sign * sqrt(C1 - V) - half), r, quadrature).subs(
                {r: y, C1: constants[0]}
            ),
            constants[1] + x,
        )
        for sign in (1, -1)
    ]


def quadratic_solution(
    second: Expr,
    jet: Jet,
    constants: tuple[Expr, Expr],
    quadrature: Quadrature,
    energy: bool = True,
) -> list[tuple[Expr, Expr]]:
    """Both sides of int du/sqrt(C1 - V(u)) = +-t(x) + C2; [] without an integral,
    energy=False: or if it is the energy of an autonomous ODE.

    >>> from sympy import symbols
    >>> x, y, p, q, C1, C2 = symbols("x y p q C1 C2", positive=True)
    >>> f = lambda e, v: e.integrate(v)
    >>> [t for _, t in quadratic_solution(y**2 / x**5, (x, y, p, q), (C1, C2), f)]
    [C2 - 1/x, C2 + 1/x]
    """
    if not energy and (b := _slopes(second, jet)) and b[1] == 0 and not second.has(jet[0]):
        # y'' = b2(y) y'**2 + b0(y): if there is one, it is the energy
        return []
    integral = quadratic_integral(second, jet)
    if integral is None or (not energy and integral.is_energy(jet[0])):
        return []
    r = Dummy("r", positive=True)
    if (found := autonomous(second, jet, integral, r, quadrature)) is None:
        return _by_energy(second, jet, integral, constants, quadrature)
    V = quadrature(found.force, r) if found.force != 0 else S.Zero
    C1 = Dummy("C", positive=True)
    left = _root_integral(1 / sqrt(C1 - V), r, quadrature).subs(r, found.u).subs(C1, constants[0])
    t = quadrature(found.rate, jet[0])
    return [(left, constants[1] + sign * t) for sign in (1, -1)]
