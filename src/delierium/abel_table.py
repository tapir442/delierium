"""Solvable Abel equations of the second kind in canonical form y y' - y =
f(x), with their solutions in parametric form x = X(tau), y = Y(tau):
Polyanin-Zaitsev, Handbook of Exact Solutions for ODEs (2nd ed., 2003),
1.3.1-2, equations 4-43 and 53-60 (#218). Not here: 1 and 2 (f constant
or linear, solved in ode_classes), 3 (two parameters from a cubic), 6 and
73-76 (particular solutions only), 44-52 (Weierstrass' function), 61-72
(transformations to other equations), and 11, 13, 42, 59, whose printed
solutions do not satisfy their equations. Corrected misprints, found by
fitting A along the curves: the relations of 10 (base (1 - m)/(m + 3), and a second form), 19
(A = -a**3/6), 24 (A = 3 sqrt(a)), 26 (A = 16/9 (3a)**(3/2)), 27 (A = 5
(48 a)**(2/5) a**2), 38 (A = -2 sqrt(3a) with I, K), 39 (A = -+sqrt(a)/3),
and in 31, 2 deg., x squared and theta_2**3 in y.

A sign written +- in the book is s here, -+ is -s; the upper sign is s = 1.
The book's notation is built per group (E_m, P_2, S_1, Z_nu, I_1, ...).
An entry holds f, its parameters, the relation between them and the
parameter a of the solution (A = 2 sqrt(a), ...), and X, Y in a, the
parameters, tau and one constant C. The tables are checked by
tests/test_abel_table.py: every curve satisfies its equation.
"""

from dataclasses import dataclass

from sympy import (
    Expr,
    Integral,
    Rational,
    S,
    Symbol,
    besseli,
    besselj,
    besselk,
    bessely,
    cos,
    cosh,
    exp,
    log,
    sin,
    sinh,
    sqrt,
    symbols,
    tan,
    tanh,
)

__all__ = ["TABLE", "AbelEntry"]

x, tau, C = symbols("x tau C")
a, A, B, m, n = symbols("a A B m n")
s = Symbol("s")  # the sign: 1 upper, -1 lower

r = Rational


@dataclass(frozen=True)
class AbelEntry:
    """Equation `number` of the handbook, 1.3.1: y y' - y = f(x), f with the
    `parameters`; `relation` = 0 links them to a (None: a is not used); the
    solution x = X, y = Y in tau, C, a, s and the parameters."""

    number: int
    f: Expr
    parameters: tuple[Symbol, ...]
    relation: Expr | None
    X: Expr
    Y: Expr


_rho = Symbol("rho")


def _integral(e: Expr) -> Expr:
    """An antiderivative in tau, as Integral(e(rho), (rho, tau)): tau can be
    substituted."""
    return Integral(e.subs(tau, _rho), (_rho, tau))


# 10-15: E_{m,l} = int (1 +- tau**(m+1))**(1/(l-2)) dtau - C, E_m = E_{m,0},
# R_m = sqrt(1 +- tau**(m+1)), F_m = R_m E_m - tau
def _e_m(k: Expr, l: Expr = S.Zero) -> Expr:
    return _integral((1 + s * tau ** (k + 1)) ** (1 / (l - 2))) - C


def _r_m(k: Expr) -> Expr:
    return sqrt(1 + s * tau ** (k + 1))


def _f_m(k: Expr) -> Expr:
    return _r_m(k) * _e_m(k) - tau


# 16-18
_f = _integral(exp(-s * tau**2)) - C
_g = 2 * tau * _f + s * exp(-s * tau**2)

# 19-21
_L = log(C * (sqrt(tau) + sqrt(tau + 1)))
_E19 = sqrt(tau * (tau + 1)) - _L
_R19 = sqrt((tau + 1) / tau)
_F19 = 1 - sqrt((tau + 1) / tau) * _L

# 22-25
_P2 = s * (tau**2 - 1)
_P3 = tau**3 - 3 * tau + C
_P4 = s * (tau**4 - 6 * tau**2 + 4 * C * tau - 3)

# 26-29
_S1 = exp(sqrt(3) * tau) + C * sin(tau)
_S2 = 2 * exp(sqrt(3) * tau) - C * sin(tau) + sqrt(3) * C * cos(tau)
_S3 = 2 * exp(sqrt(3) * tau) - C * sin(tau) - sqrt(3) * C * cos(tau)
_S4 = 4 * _S1 * _S3 - _S2**2

# 30-31
_T1 = tanh(tau + C) + tan(tau)
_T2 = tanh(tau + C) - tan(tau)
_t1 = cosh(tau) - sin(tau + C)
_t2 = sinh(tau) + cos(tau + C)
_t3 = sinh(tau) - cos(tau + C)


# 32-43: Z_nu = J_nu + C Y_nu (upper sign), I_nu + C K_nu (lower sign);
# f_nu = tau Z_nu' + nu Z_nu, Z = Z_{1/3}, U1 = tau Z' + Z/3, U2 = U1**2 +-
# tau**2 Z**2, U3 = +-2/3 tau**2 Z**3 - 2 U1 U2
def _z_nu(nu: Expr, sign: int) -> Expr:
    if sign == 1:
        return besselj(nu, tau) + C * bessely(nu, tau)
    return besseli(nu, tau) + C * besselk(nu, tau)


def _fnu(nu: Expr, sign: int) -> Expr:
    Z = _z_nu(nu, sign)
    return tau * Z.diff(tau) + nu * Z


def _u_123(sign: int) -> tuple[Expr, Expr, Expr, Expr]:
    Z = _z_nu(r(1, 3), sign)
    U1 = tau * Z.diff(tau) + Z / 3
    U2 = U1**2 + sign * tau**2 * Z**2
    U3 = sign * r(2, 3) * tau**2 * Z**3 - 2 * U1 * U2
    return Z, U1, U2, U3


# 53-60: I = int tau dtau / sqrt(+-(4 tau**3 - 1)), R = sqrt(+-(4 tau**3 -
# 1)), I1 = tau (2 I -+ R/tau + C), I2 = (R I1 - 1)/tau, I3 = 4 tau I1**2 -+
# I2**2
_R53 = sqrt(s * (4 * tau**3 - 1))
_I = _integral(tau / _R53)
_I1 = tau * (2 * _I - s * _R53 / tau + C)
_I2 = (_R53 * _I1 - 1) / tau
_I3 = 4 * tau * _I1**2 - s * _I2**2


def _bessel_entries(sign: int) -> list[AbelEntry]:
    """32-43 for one sign (the Bessel functions differ, s cannot choose
    them)."""
    Z, U1, U2, U3 = _u_123(sign)
    nu = 1 / (n + 2)
    Zn, fn = _z_nu(nu, sign), _fnu(nu, sign)
    Zb = _z_nu(a, sign)
    Z0 = _z_nu(S.Zero, sign)
    Z0p = Z0.diff(tau)
    Z32, f32 = _z_nu(r(3, 2), sign), _fnu(r(3, 2), sign)
    t = sign
    return [
        AbelEntry(
            32,
            A * x ** r(-1, 2),
            (A,),
            A + t * a ** r(3, 2) / 3,
            a * tau ** r(-4, 3) * Z**-2 * U1**2,
            a * tau ** r(-4, 3) * Z**-2 * U2,
        ),
        AbelEntry(
            33,
            A * x**-2,
            (A,),
            A + 36 * a**3,
            2 * a * tau ** r(4, 3) * Z**2 / U2,
            t * 3 * a * tau ** r(-2, 3) * U3 / (Z * U2),
        ),
        AbelEntry(
            34,
            A * (n + 2) * (sqrt(x) + 2 * (n + 2) * A + (n + 1) * (n + 3) * A**2 / sqrt(x)),
            (A, n),
            A - nu * sqrt(a),
            a * Zn**-2 * (fn - (nu + 1) * Zn) ** 2,
            a * Zn**-2 * (fn**2 - 2 * nu * Zn * fn + t * tau**2 * Zn**2),
        ),
        AbelEntry(
            35,
            A * (n + 2) * (sqrt(x) + 2 * (n + 2) * A + (2 * n + 3) * A**2 / sqrt(x)),
            (A, n),
            A + t * nu * sqrt(a),
            a * fn**-2 * (tau**2 * Zn + t * (2 - nu) * fn) ** 2,
            t * a * tau**2 * fn**-2 * (fn**2 + 2 * (1 - nu) * Zn * fn + t * tau**2 * Zn**2),
        ),
        AbelEntry(
            36,
            A * sqrt(x) + 2 * A**2 + B / sqrt(x),
            (A, B),
            a - sqrt(1 - B / A**3),
            A**2 * Zb**-2 * (tau * Zb.diff(tau) - Zb) ** 2,
            A**2 * Zb**-2 * (tau**2 * Zb.diff(tau) ** 2 - (a**2 - t * tau**2) * Zb**2),
        ),
        AbelEntry(
            37,
            2 * A**2 - A * sqrt(x),
            (A,),
            A - sqrt(a),
            a * Z0p**-2 * (tau * Z0 + t * 2 * Z0p) ** 2,
            t * a * tau * Z0p**-2 * (tau * Z0p**2 + 2 * Z0 * Z0p + t * tau * Z0**2),
        ),
        AbelEntry(
            38,
            -r(12, 49) * x + r(6, 49) * A * (sqrt(x) + 8 * A + 5 * A**2 / sqrt(x)),
            (A,),
            A - t * 2 * sqrt(3 * a),
            3 * a * U1**-4 * (5 * U1**2 - 7 * tau**2 * Z**2) ** 2,
            28 * a * tau**2 * Z**2 * U1**-4 * (3 * tau**2 * Z**2 - Z * U1 - 3 * U1**2),
        ),
        AbelEntry(
            39,
            -r(6, 25) * x + r(6, 25) * A * (2 * sqrt(x) + 7 * A + 4 * A**2 / sqrt(x)),
            (A,),
            A + t * sqrt(a) / 3,
            a * tau**-4 * Z**-6 * (U1 * U2 - 2 * U3) ** 2,
            5 * a * tau**-4 * Z**-6 * U2 * (U2**2 - U1 * U3),
        ),
        AbelEntry(
            40,
            -r(3, 16) * x + 3 * A * x ** r(-1, 3) - 12 * A**2 * x ** r(-5, 3),
            (A,),
            A - a ** r(4, 3) / 8,
            a * f32 ** r(3, 2) / (tau ** r(3, 2) * Z32 ** r(3, 2)),
            3
            * a
            / 4
            * (f32**2 - 2 * Z32 * f32 - tau**2 * Z32**2)
            / (tau ** r(3, 2) * Z32 ** r(3, 2) * sqrt(f32)),
        ),
        AbelEntry(
            41,
            r(3, 8) * x
            + r(3, 8) * sqrt(x**2 + t * B**2)
            + t * 3 * B**2 / (16 * sqrt(x**2 + t * B**2)),
            (B,),
            B**2 - r(3, 2) * a**2,
            -a / 4 / tau * Z ** r(-3, 2) / sqrt(U1) / U2 * (2 * tau**2 * Z**3 * U1 - t * 3 * U2**2),
            -t
            * a
            / 8
            / tau
            * Z ** r(-3, 2)
            / sqrt(U1)
            / U2
            * (3 * U2**2 - 12 * U1**2 * U2 + t * 4 * tau**2 * Z**3 * U1),
        ),
        AbelEntry(
            43,
            -r(3, 32) * x - r(3, 32) * sqrt(x**2 + a**2) + 15 * a**2 / (64 * sqrt(x**2 + a**2)),
            (a,),
            None,
            a / 2 * U2 ** r(-3, 2) / U3 * (U3**2 - U2**3),
            a / 24 * U2 ** r(-3, 2) / U3 * (3 * U3**2 - 12 * U2**3 + t * 4 * tau**2 * Z**3 * U3),
        ),
    ]


def _table() -> list[AbelEntry]:  # pylint: disable=too-many-locals
    E3, R3, F3 = _e_m(S(3)), _r_m(S(3)), _f_m(S(3))
    Em, Rm = _e_m(m), _r_m(m)
    E15, F15 = _e_m(r(-5, 3)), _f_m(r(-5, 3))
    L4 = _integral(1 / (1 + s * tau**2)) - C
    R4 = sqrt(1 + s * tau**2)
    D = sqrt(4 * A + 1)
    q = ((2 * tau + 1 - D) / (2 * tau + 1 + D)) ** (1 / D)
    V = (tau**2 + tau - A) * q
    W = C + 2 * B * _integral(q)
    lg7 = tau - log(1 + tau) - C
    lg8 = A * log(tau + sqrt(tau**2 + A * B)) + C
    return [
        AbelEntry(
            4,
            2 * A * (sqrt(x) + 4 * A + 3 * A**2 / sqrt(x)),
            (A,),
            A + sqrt(a) / 2,
            a / 4 * (3 + s * 2 * tau * L4) ** 2,
            s * a * L4 * (R4**2 * L4 + tau),
        ),
        AbelEntry(
            5,
            A * x + B / x - B**2 / x**3,
            (A, B),
            None,
            (V / W) ** r(-1, 2),
            (tau + 1) * (V / W) ** r(-1, 2) - B * sqrt(V / W),
        ),
        AbelEntry(
            7,
            A / x - A**2 / x**3,
            (A,),
            A - a**2 / 2,
            a / tau * sqrt(lg7),
            a * ((1 + tau) / tau * sqrt(lg7) - tau / (2 * sqrt(lg7))),
        ),
        AbelEntry(
            8,
            A + B * exp(-2 * x / A),
            (A, B),
            None,
            A * log(sqrt(tau**2 + A * B) / lg8),
            tau * lg8 / sqrt(tau**2 + A * B) - A,
        ),
        AbelEntry(
            9,
            A * (exp(2 * x / A) - 1),
            (A,),
            None,
            A * log((tau**2 + 1) / tau * (_integral(1 / (1 + tau**2)) - C)),
            A / tau * (tau + (tau**2 - 1) * (_integral(1 / (1 + tau**2)) - C)),
        ),
        AbelEntry(
            10,
            -2 * (m + 1) / (m + 3) ** 2 * x + A * x**m,
            (A, m),
            A - s * (m + 1) / 2 * ((1 - m) / (m + 3)) ** (m + 1) * a ** (1 - m),
            (m + 3) / (m - 1) * a * tau * Em ** (2 / (m - 1)),
            a * Em ** (2 / (m - 1)) * (Rm * Em + 2 / (m - 1) * tau),
        ),
        # 10 for m > 1 and a symbol m: the base above is negative there, A complex
        AbelEntry(
            10,
            -2 * (m + 1) / (m + 3) ** 2 * x + A * x**m,
            (A, m),
            A - s * (m + 1) / 2 * ((m - 1) / (m + 3)) ** (m + 1) * a ** (1 - m),
            (m + 3) / (m - 1) * a * tau * Em ** (2 / (m - 1)),
            a * Em ** (2 / (m - 1)) * (Rm * Em + 2 / (m - 1) * tau),
        ),
        AbelEntry(
            12,
            2 * (m - 1) / (m - 3) ** 2 * x
            + 2
            * A
            / (m - 3) ** 2
            * (
                m * (m + 3) * sqrt(x)
                + (4 * m**2 + 3 * m + 9) * A
                + 3 * m * (m + 3) * A**2 / sqrt(x)
            ),
            (A, m),
            A + sqrt(a) / (m - 3),
            a / (m - 3) ** 2 * tau**-2 * ((m - 3) * Rm * Em + 3 * tau) ** 2,
            a
            / (m - 3)
            * tau**-2
            * Em
            * (s * (m - 1) * tau ** (m + 1) * Em - 2 * Em + 2 * tau * Rm),
        ),
        AbelEntry(
            14,
            r(4, 9) * x + 2 * A * x**2 + 2 * A**2 * x**3,
            (A,),
            None,
            F3 / (3 * A * tau),
            E3 * (tau * R3 - E3 + s * tau**4 * E3) / (9 * A * tau**2),
        ),
        AbelEntry(
            15,
            -r(3, 16) * x + 5 * A * x ** r(-1, 3) - 12 * A**2 * x ** r(-5, 3),
            (A,),
            A - a ** r(4, 3) / 24,
            a * sqrt(tau) * E15 ** r(-3, 2) * F15 ** r(3, 2),
            a
            / 4
            * sqrt(tau)
            * E15 ** r(-3, 2)
            / sqrt(F15)
            * (F15**2 - 2 * tau * F15 - tau ** r(-2, 3) * E15**2),
        ),
        AbelEntry(
            16,
            A / x,
            (A,),
            A + s * 2 * a**2,
            a / _f * exp(-s * tau**2),
            a / _f * (exp(-s * tau**2) + s * 2 * tau * _f),
        ),
        AbelEntry(
            17,
            -x / 4 + A / 4 * (sqrt(x) + 5 * A + 3 * A**2 / sqrt(x)),
            (A,),
            A - sqrt(a) / 4,
            a / 16 * (3 + s * 8 * tau * _f * exp(s * tau**2)) ** 2,
            a * _f * exp(s * tau**2) * ((2 * tau**2 + s) * _f * exp(s * tau**2) + s * tau),
        ),
        AbelEntry(
            18,
            s * 2 * a**2 / sqrt(x**2 + s * 8 * a**2),
            (a,),
            None,
            s * a / (_f * _g) * (_g**2 - s * 2 * _f**2),
            a / (_f * _g) * (exp(-s * tau**2) * _g - 2 * _f**2),
        ),
        AbelEntry(
            19,
            2 * x + A / x**2,
            (A,),
            A + a**3 / 6,
            a / 3 * _E19 ** r(-2, 3) * tau,
            a * _E19 ** r(-2, 3) * (r(2, 3) * tau - _R19 * _E19),
        ),
        AbelEntry(
            20,
            -r(6, 25) * x + r(2, 25) * A * (2 * sqrt(x) + 19 * A + 6 * A**2 / sqrt(x)),
            (A,),
            A + sqrt(a),
            a * tau**-2 * (5 * _R19 * _E19 - 3 * tau) ** 2,
            5 * a * tau**-3 * _E19 * ((2 * tau + 3) * _E19 - 2 * tau**2 * _R19),
        ),
        AbelEntry(
            21,
            r(3, 8) * x + r(3, 8) * sqrt(x**2 + a**2) - a**2 / (16 * sqrt(x**2 + a**2)),
            (a,),
            None,
            a / (2 * sqrt(2)) * (_E19**2 - 2 * tau**2 * _F19) / (tau * _E19 * sqrt(_F19)),
            a / (4 * sqrt(2)) * (4 * tau * _F19**2 - _E19**2) / (tau * _E19 * sqrt(_F19)),
        ),
        AbelEntry(
            22,
            -r(4, 25) * x + A / sqrt(x),
            (A,),
            A - s * r(4, 5) * a * sqrt(5 * a),
            5 * a * _P2**2 * _P3 ** r(-4, 3),
            4 * a * _P3 ** r(-4, 3) * (_P2**2 - tau * _P3),
        ),
        AbelEntry(
            23,
            -r(9, 100) * x + A * x ** r(-5, 3),
            (A,),
            A - s * 9 * a**2 * (10 * a) ** r(2, 3),
            10 * a * _P3 ** r(3, 2) * _P4 ** r(-9, 8),
            9 * a * _P3 ** r(-1, 2) * _P4 ** r(-9, 8) * (_P3**2 - _P2 * _P4),
        ),
        AbelEntry(
            24,
            -r(12, 49) * x + r(2, 49) * A * (5 * sqrt(x) + 34 * A + 15 * A**2 / sqrt(x)),
            (A,),
            A - 3 * sqrt(a),
            a * _P2**-4 * (14 * tau * _P3 - 9 * _P2**2) ** 2,
            28 * a * _P2**-4 * _P3 * (4 * tau**2 * _P3 - 3 * tau * _P2**2 - s * _P2 * _P3),
        ),
        AbelEntry(
            25,
            -r(12, 49) * x + r(1, 98) * A * (25 * sqrt(x) + 41 * A + 10 * A**2 / sqrt(x)),
            (A,),
            A + 8 * sqrt(a),
            a * _P3**-4 * (21 * _P2 * _P4 - 16 * _P3**2) ** 2,
            21 * a * _P3**-4 * _P4 * (9 * _P2**2 * _P4 - s * _P4**2 - 8 * _P2 * _P3**2),
        ),
        AbelEntry(
            26,
            -r(2, 9) * x + A / sqrt(x),
            (A,),
            A - r(16, 9) * (3 * a) ** r(3, 2),
            3 * a * _S1**-2 * _S2**2,
            2 * a * _S1**-2 * (_S2**2 - 2 * _S1 * _S3),
        ),
        AbelEntry(
            27,
            -r(5, 36) * x + A * x ** r(-7, 5),
            (A,),
            A - 5 * (48 * a) ** r(2, 5) * a**2,
            48 * a * _S1 ** r(5, 2) * _S4 ** r(-5, 4),
            5 * a * _S1 ** r(-1, 2) * _S4 ** r(-5, 4) * (8 * _S1**3 - _S2 * _S4),
        ),
        AbelEntry(
            28,
            -r(12, 49) * x + r(6, 49) * A * (-3 * sqrt(x) + 23 * A + 12 * A**2 / sqrt(x)),
            (A,),
            A - sqrt(a) / 2,
            a * _S2**-4 * (7 * _S1 * _S3 - 2 * _S2**2) ** 2,
            -7 * a * _S1 * _S2**-4 * (4 * _S1**2 * _S2 - 4 * _S1 * _S3**2 + _S2**2 * _S3),
        ),
        AbelEntry(
            29,
            -r(30, 121) * x + r(3, 242) * A * (21 * sqrt(x) + 35 * A + 6 * A**2 / sqrt(x)),
            (A,),
            A + 32 * sqrt(a),
            a * _S1**-6 * (11 * _S2 * _S4 - 64 * _S1**3) ** 2,
            -11 * a * _S1**-6 * _S4 * (_S4**2 - 5 * _S2**2 * _S4 + 32 * _S1**3 * _S2),
        ),
        AbelEntry(
            30,
            -r(3, 16) * x + A * x ** r(-5, 3),
            (A,),
            A + 12 * a ** r(8, 3),
            8 * a * _T1 ** r(-3, 2),
            3 * a * _T1 ** r(-3, 2) * (2 - _T1 * _T2),
        ),
        AbelEntry(
            30,
            -r(3, 16) * x + A * x ** r(-5, 3),
            (A,),
            A - 3 * a**2 * (4 * a) ** r(2, 3),
            4 * a * _t1 ** r(3, 2) * _t2 ** r(-3, 2),
            3 * a * _t1 ** r(-1, 2) * _t2 ** r(-3, 2) * (_t1**2 - _t2 * _t3),
        ),
        AbelEntry(
            31,
            -r(12, 49) * x + r(4, 49) * A * (-10 * sqrt(x) + 27 * A + 10 * A**2 / sqrt(x)),
            (A,),
            A + 2 * sqrt(a),
            a * (10 - 7 * _T1 * _T2) ** 2,
            7 * a * _T1 * (_T1**3 + 3 * _T1 * _T2**2 - 4 * _T2),
        ),
        AbelEntry(
            31,
            -r(12, 49) * x + r(4, 49) * A * (-10 * sqrt(x) + 27 * A + 10 * A**2 / sqrt(x)),
            (A,),
            A - sqrt(a),
            a * _t1**-4 * (7 * _t2 * _t3 - 5 * _t1**2) ** 2,
            -7 * a * _t1**-4 * _t2 * (_t2**3 - 3 * _t2 * _t3**2 + 2 * _t1**2 * _t3),
        ),
        # 38 and 40 hold with I, K only
        *(e for e in _bessel_entries(1) if e.number not in (38, 40)),
        *_bessel_entries(-1),
        AbelEntry(
            53,
            -r(12, 49) * x + A * sqrt(x),
            (A,),
            A - s * r(12, 49) * sqrt(7 * a),
            7 * a * tau**2 * (_I + C) ** -4,
            -2 * a * (_I + C) ** -4 * (_I * _R53 + C * _R53 - 2 * tau**2),
        ),
        AbelEntry(
            54,
            6 * x + A * x**-4,
            (A,),
            A + s * 150 * a**5,
            a * tau ** r(-3, 5) * _I1 ** r(-2, 5),
            a * tau ** r(-3, 5) * _I1 ** r(-2, 5) * (5 * _R53 * _I1 - 2),
        ),
        AbelEntry(
            55,
            20 * x + A / sqrt(x),
            (A,),
            A - s * 108 * a ** r(3, 2),
            a * _I1 ** r(-4, 3) * _I2**2,
            -4 * a * _I1 ** r(-4, 3) * (_I2**2 - s * 9 * tau * _I1**2),
        ),
        AbelEntry(
            56,
            r(15, 4) * x + A * x**-7,
            (A,),
            A - s * r(3, 4) * a**8,
            a * sqrt(_I1) * _I3 ** r(-3, 8),
            a / 2 * _I1 ** r(-3, 2) * _I3 ** r(-3, 8) * (_I2 * _I3 - 3 * _I1**2),
        ),
        AbelEntry(
            57,
            -r(10, 49) * x + r(2, 49) * A * (4 * sqrt(x) + 61 * A + 12 * A**2 / sqrt(x)),
            (A,),
            A - sqrt(a),
            a * (7 * _R53 * _I1 - 3) ** 2,
            14 * a * _I1 * (s * (10 * tau**3 - 1) * _I1 - _R53),
        ),
        AbelEntry(
            58,
            -r(12, 49) * x + r(2, 49) * A * (sqrt(x) + 166 * A + 55 * A**2 / sqrt(x)),
            (A,),
            A - s * sqrt(a),
            a * _I2**-4 * (42 * tau * _I1**2 - s * 5 * _I2**2) ** 2,
            -s * 84 * a * _I1**2 * _I2**-4 * (3 * tau * _I2**2 + _I2 - s * 12 * tau**2 * _I1**2),
        ),
        AbelEntry(
            60,
            r(15, 4) * x + 6 * A * x ** r(-1, 3) - 3 * A**2 * x ** r(-5, 3),
            (A,),
            A + a * (2 * a) ** r(1, 3) / 3,
            2 * a * tau ** r(3, 2) * _I1 ** r(3, 2) * _I2 ** r(-3, 4),
            a
            * tau ** r(-1, 2)
            * _I1 ** r(-1, 2)
            * _I2 ** r(-3, 4)
            * (2 * tau * _I2**2 + _I2 - 3 * tau**2 * _I1**2),
        ),
    ]


TABLE: list[AbelEntry] = _table()
