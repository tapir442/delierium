"""Check delierium against the catalogue of equations with known symmetries.

For every entry of tests/symmetry_catalog.py: each listed generator solves the
determining equations, and the Janet basis of the determining equations has
the expected dimension of the symmetry algebra. A complete list of generators
of a finite algebra is closed under commutators.

Slow (the whole catalogue takes over a minute, 15 s with -n auto), so
deselected by default; run with

    uv run pytest -m slow -n auto tests/test_symmetry_catalog.py
"""

import random
from functools import cache

import pytest
from sympy import (
    Derivative,
    Matrix,
    Poly,
    Rational,
    Symbol,
    cancel,
    expand,
    numer,
    oo,
    symbols,
    together,
)
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.rings import ring

from delierium import (
    LieAlgebra,
    determining_janet_basis,
    scaling_symmetries,
    verify_symmetries,
)

from .symmetry_catalog import CATALOG, INFINITE, KAMKE_FIRST_ORDER

pytestmark = pytest.mark.slow

# Known problems, by entry name. An xfail that starts passing fails the run
# (xfail_strict), so remove the entry here when the problem is fixed. The
# commutator check does not use the equations and is not marked.
XFAIL: dict[str, str] = {
    "Bluman-Kumei Exercise 4.3-9: incompressible Navier-Stokes in 3D": "#173: no orderly leaders: "
    "the continuity equation takes the u leader, the pressure only p_x (whose value has u_xx)",
    "CRC 2, 11.3.1.1: 2D Navier-Stokes equations": "#173: no orderly leaders, as in 3D",
    "CRC 2, 11.3.2: steady 2D convection": "#173: no orderly leaders, as for Navier-Stokes",
}
# Known problems of the Janet basis (dimension and its algebra; the generators are confirmed)
XFAIL_DIMENSION: dict[str, str] = {
    "Polyanin-Zaitsev 2.3.1.21: Emden-Fowler y'' = A x**(-20/7) y**(2)": "#214: wrong basis",
    "Polyanin-Zaitsev 2.3.1.20: Emden-Fowler y'' = A x**(-15/7) y**(2)": "#214: wrong basis",
    "Polyanin-Zaitsev 2.6.1.33: x y'' - (-7*n-15) y' = A x**(n + 1) y**(2)": "#214: wrong basis",
    "Polyanin-Zaitsev 2.6.1.34: x y'' - (-(7*n+20)/6) y' = A x**(n + 1) y**(2)": "#214",
    "Polyanin-Zaitsev 2.5.2.85: y'' = A x**(2) y**(-20/7) y'**(3)": "#214: wrong basis",
    "Polyanin-Zaitsev 2.5.2.82: y'' = A x**(2) y**(-15/7) y'**(3)": "#214: wrong basis",
}
# Dimension checks too slow for the catalogue run; the dimension was computed once.
SLOW_DIMENSION: dict[str, str] = {}
# Algebra checks too slow for the catalogue run (over 45 s each); the dimension
# check of the entry stays
SLOW_ALGEBRA: set[str] = {
    "EqWorld ODE 3.32: x y'' = f(x**n exp(a y)) y'",
    "Painlevé V: y'' = (1/(2 y) + 1/(y - 1)) y'**2 - y'/x + (y - 1)**2 (a y + b/y)/x**2"
    " + c y/x + d y (y + 1)/(y - 1)",
    "Painlevé VI: y'' = (1/y + 1/(y - 1) + 1/(y - x)) y'**2/2 - (1/x + 1/(x - 1) + 1/(y - x)) y'"
    " + y (y - 1) (y - x)/(x**2 (x - 1)**2) (a + b x/y**2 + c (x - 1)/(y - 1)**2"
    " + d x (x - 1)/(y - x)**2)",
}


def entry_param(entry, check):
    marks = []
    if entry.name in XFAIL and check != "algebra":
        marks.append(pytest.mark.xfail(reason=XFAIL[entry.name]))
    elif check in ("dimension", "janet algebra") and entry.name in XFAIL_DIMENSION:
        marks.append(pytest.mark.xfail(reason=XFAIL_DIMENSION[entry.name]))
    elif check == "dimension" and entry.name in SLOW_DIMENSION:
        marks.append(pytest.mark.skip(reason=SLOW_DIMENSION[entry.name]))
    elif check == "janet algebra" and entry.name in SLOW_ALGEBRA:
        marks.append(pytest.mark.too_slow)
    elif check == "dimension" and entry.dimension is None:
        marks.append(pytest.mark.skip(reason="the sources disagree on the dimension"))
    return pytest.param(entry, marks=marks, id=entry.name)


@cache
def janet_basis(entry):
    """The Janet basis of the determining equations, once per entry
    (test_dimension and test_algebra_of_the_janet_basis)."""
    indep, dep = entry.variables()
    return determining_janet_basis(entry.parsed_equations(), dep, indep)


@cache
def given_algebra(entry):
    """The Lie algebra of the listed generators, once per entry (its
    structure constants are cached)."""
    coordinates = [Symbol(v) for v in entry.independent + entry.dependent]
    return LieAlgebra(entry.parsed_generators(), coordinates)


@pytest.mark.parametrize("entry", [entry_param(e, "generators") for e in CATALOG if e.generators])
def test_generators(entry):
    """Every listed generator solves the determining equations."""
    indep, dep = entry.variables()
    eqs = entry.parsed_equations()
    for result in verify_symmetries(eqs, dep, indep, entry.parsed_generators()):
        assert result, (result.generator, result.nonzero_residues())


@pytest.mark.parametrize("entry", [entry_param(e, "dimension") for e in CATALOG])
def test_dimension(entry):
    """The Janet basis has the expected dimension of the symmetry algebra."""
    check_dimension(entry)


def check_dimension(entry):
    dimension = janet_basis(entry).rank()  # the dimension of the symmetry algebra
    assert (INFINITE if dimension == oo else dimension) == entry.dimension


@pytest.mark.parametrize(
    "entry",
    [
        entry_param(e, "algebra")
        for e in CATALOG
        if e.dimension not in (INFINITE, None) and len(e.generators) == e.dimension
    ],
)
def test_closed_under_commutators(entry):
    """The generators of a complete list span a Lie algebra: every commutator
    is a constant linear combination of them (NotClosedError otherwise)."""
    assert len(given_algebra(entry).structure_constants) == entry.dimension


@pytest.mark.parametrize(
    "entry",
    [
        entry_param(e, "janet algebra")
        for e in CATALOG
        if e.dimension not in (INFINITE, None) and len(e.generators) == e.dimension
    ],
)
def test_algebra_of_the_janet_basis(entry):
    """The Lie algebra from the Janet basis of the determining equations,
    without generators (LieAlgebra.from_janet_basis), is that of the
    complete list of generators: the same derived and lower central series,
    center, rank of the Killing form and, up to dimension 4, type."""

    def invariants(algebra):
        return (
            algebra.dimension,
            algebra.derived_series(),
            algebra.lower_central_series(),
            algebra.center().rows,
            algebra.killing_form().rank(simplify=True),
            str(algebra.type()),
        )

    assert invariants(LieAlgebra.from_janet_basis(janet_basis(entry))) == invariants(
        given_algebra(entry)
    )


def pure_scaling(generator, coordinates):
    """The constants c with generator = sum c_i z_i d/dz_i, or None."""
    factors = [cancel(g / z) for g, z in zip(generator, coordinates, strict=True)]
    return None if any(f.has(*coordinates) for f in factors) else factors


@pytest.mark.parametrize("entry", [entry_param(e, "scalings") for e in CATALOG])
def test_scaling_symmetries(entry):
    """#48: the scalings found by linear algebra on the exponents are
    symmetries, and every listed generator that is a pure scaling lies in
    their span."""
    indep, dep = entry.variables()
    eqs = entry.parsed_equations()
    scalings = scaling_symmetries(eqs, dep, indep)
    for result in verify_symmetries(eqs, dep, indep, scalings):
        assert result, (result.generator, result.nonzero_residues())
    coordinates = [Symbol(v) for v in entry.independent + entry.dependent]
    span = Matrix([pure_scaling(g, coordinates) for g in scalings]) if scalings else None
    for generator in entry.parsed_generators():
        factors = pure_scaling(generator, coordinates)
        if factors is None or all(f == 0 for f in factors):
            continue
        assert span is not None, generator
        rank = span.rank(simplify=True)
        assert span.col_join(Matrix([factors])).rank(simplify=True) == rank, generator


def _prem(f, g, x):
    """The pseudo-remainder of f by g as polynomials in the generator x of
    their ring (Poly.prem): lc(g)**(deg f - deg g + 1) f modulo g."""
    n, lc = g.degree(x), g.coeff_wrt(x, g.degree(x))
    e = f.degree(x) - n + 1
    while f and f.degree(x) >= n:
        f = lc * f - f.coeff_wrt(x, f.degree(x)) * x ** (f.degree(x) - n) * g
        e -= 1
    return lc ** max(e, 0) * f


def _series_dimension(G, X, Y, p, N):
    """The dimension of the solutions of degree N of series_dimensions."""
    # all arithmetic in QQ[a, b, X, Y, p] (sparse): Expr and Poly conversions were minutes
    exponents = [(i, j) for i in range(N + 1) for j in range(N + 1 - i)]
    m = len(exponents)
    R, *gens = ring([*symbols(f"a:{m}"), *symbols(f"b:{m}"), X, Y, p], QQ)
    X, Y, p = gens[2 * m :]
    G = R.from_expr(G)
    xi, eta = (
        sum((c * X**i * Y**j for c, (i, j) in zip(cs, exponents, strict=True)), R.zero)
        for cs in (gens[:m], gens[m : 2 * m])
    )
    eta1 = eta.diff(X) + (eta.diff(Y) - xi.diff(X)) * p - xi.diff(Y) * p**2
    remainder = _prem(xi * G.diff(X) + eta * G.diff(Y) + eta1 * G.diff(p), G, p)
    rows = {}
    for monomial, c in remainder.terms():
        *unknown, i, j, k = monomial
        if i + j < N:
            rows.setdefault((i, j, k), {})[unknown.index(1)] = c
    M = DomainMatrix(dict(enumerate(rows.values())), (len(rows), 2 * m), QQ)
    return 2 * m - M.rank()


def series_dimensions(F, x, y, p, orders, seed=0):
    """Dimensions of the truncated power series solutions (xi, eta of degree
    N around a regular point) of the symmetry condition of F(x, y, p) = 0,
    p = y', polynomial in p: F divides pr X F as polynomials in p. Only the
    Taylor coefficients of the pseudo-remainder below degree N are exact, so
    only those must vanish. Independent of delierium's determining equations;
    the dimensions settle at that of the symmetry algebra."""
    rng = random.Random(seed)
    params = sorted(F.free_symbols - {x, y, p}, key=str)
    F = numer(together(F.subs({a: Rational(rng.randint(2, 9), rng.randint(2, 5)) for a in params})))
    X, Y = Symbol("X"), Symbol("Y")
    while True:
        x0, y0 = (Rational(rng.randint(1, 9), rng.randint(2, 7)) for _ in range(2))
        G = expand(F.subs({x: x0 + X, y: y0 + Y}))
        if Poly(G, p).LC().subs({X: 0, Y: 0}) != 0:
            break
    return [_series_dimension(G, X, Y, p, N) for N in orders]


@pytest.mark.parametrize("entry", [pytest.param(e, id=e.name) for e in KAMKE_FIRST_ORDER])
def test_first_order_finite_algebra(entry):
    """#28: the finite dimension of first order ODEs nonlinear in y', checked
    without delierium by power series."""
    (x,), (yf,) = entry.variables()
    y, p = Symbol("y"), Symbol("p")
    [eq] = entry.parsed_equations()
    F = eq.subs(Derivative(yf, x), p).subs(yf, y)
    assert series_dimensions(F, x, y, p, (4, 5)) == [entry.dimension] * 2
