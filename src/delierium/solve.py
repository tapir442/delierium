"""Generators of the symmetry algebra from the determining equations (#9).

solve_determining_equations applies a list of steps to a SolverState (the
remaining equations, the unknown functions and constants, the
infinitesimals in terms of them), each step a function of the state; write
your own and add it to the list. The default steps:

* integrate_one_term: an equation c * d^alpha g = 0 is integrated, the
  result substituted, the equations split again;
* solve_linear_ode: a linear ODE in one unknown of one variable by dsolve;
* solve_euler_ode: a linear ODE of Euler type, sum c_k (alpha v + beta)**(k + m)
  d^k g/dv^k = 0, also with symbolic roots of the indicial polynomial;
* ansatz: the remaining unknowns as linear combinations of monomials in
  their variables and in some functions of them (log x, sqrt(t), exp(t),
  ...): the equations become a linear system for the coefficients, whose
  nullspace gives the generators.

This finds generators of elementary type; the rank of the Janet basis tells
whether all are found."""

import os
import random
import time
from collections import Counter
from collections.abc import Callable, Sequence
from itertools import combinations_with_replacement
from typing import Any, cast

import mpmath
from sympy import (
    Abs,
    Add,
    Basic,
    Derivative,
    Dummy,
    Expr,
    Function,
    Integral,
    Lambda,
    Matrix,
    Mul,
    Poly,
    PolynomialError,
    Pow,
    Rational,
    S,
    Subs,
    Symbol,
    arg,
    cancel,
    classify_ode,
    cos,
    diff,
    dsolve,
    exp,
    expand,
    expand_power_exp,
    expand_trig,
    factor_list,
    ff,
    ilcm,
    im,
    integrate,
    lambdify,
    log,
    numer,
    oo,
    powsimp,
    re,
    roots,
    simplify,
    sin,
    solve,
    sqrt,
    sympify,
    together,
)
from sympy.core.function import AppliedUndef
from sympy.polys.matrices import DomainMatrix

try:
    import symengine as _symengine
except ImportError:  # optional
    _symengine = None
from sympy.core.sympify import SympifyError
from sympy.polys.polyerrors import CoercionFailed

from delierium.determining import simplified_residue
from delierium.helpers import commensurable_families, generic_case

__all__ = [
    "SolverState",
    "Step",
    "ansatz",
    "ansatz_generators",
    "candidate_functions",
    "commutators",
    "default_steps",
    "integrate_known",
    "integrate_one_term",
    "linearly_independent",
    "reduce_determining_equations",
    "run_steps",
    "solve_algebraic",
    "solve_determining_equations",
    "solve_euler_ode",
    "solve_linear_ode",
]


def _monomials(variables: Sequence[Basic], degree: int) -> list[Expr]:
    """The distinct products of at most degree of the variables; with
    functions among them some coincide (sqrt(t)**2 = t, exp(t)*exp(-t) = 1).

    >>> from sympy import sqrt, symbols
    >>> x, y = symbols("x y")
    >>> _monomials([x, y], 2), _monomials([sqrt(x), x], 2)
    ([1, x, y, x**2, x*y, y**2], [1, sqrt(x), x, x**(3/2), x**2])
    """
    result: list[Expr] = [S.One]
    for d in range(1, degree + 1):
        for c in combinations_with_replacement(variables, d):
            m = expand(powsimp(Mul(*c)))
            if m not in result:
                result.append(m)
    return result


def _common_powers(e: Expr, variables: Sequence[Basic]) -> tuple[Expr, list[Symbol]]:
    """e with the powers B**(n + s) of a base B in the variables, n rational
    and s symbolic, written as B**n * D**k with one new symbol D = B**u per
    base and family of commensurable s (s = k u, k an integer): SymPy merges
    B**2 * B**(c/a) into B**(2 + c/a), which would otherwise be a function
    independent of B**(1 + c/a). The new symbols.

    >>> from sympy import symbols
    >>> x, a = symbols("x a")
    >>> e, (d,) = _common_powers(x ** (2 + a) + x ** (1 + a), [x])
    >>> e.subs(d, x**a)
    x**2*x**a + x*x**a
    """
    parts = []
    for a in e.atoms(Pow):
        if a.exp.is_Rational or not a.base.has(*variables):
            continue
        symbolic = expand(a.exp).as_coeff_Add()[1]
        if symbolic != 0:
            parts.append((a, a.base, symbolic))
    replacements: dict[Basic, Expr] = {}
    new: list[Symbol] = []
    for _, _, members in commensurable_families(parts):
        d = Dummy()
        new.append(d)
        for a, k in members:
            replacements[a] = a.base ** expand(a.exp).as_coeff_Add()[0] * d**k
    return e.xreplace(replacements), new


def _common_exponentials(
    e: Expr, v: Basic, coordinates: Sequence[Basic]
) -> tuple[Expr, list[Symbol]]:
    """e with the exponentials exp(q*v), q symbolic (exp(a*x)), written as
    D**k with one new symbol D = exp(u*v) per family of commensurable q
    (q = k u, k an integer). The new symbols.

    >>> from sympy import exp, symbols
    >>> x, a = symbols("x a")
    >>> e, (d,) = _common_exponentials(exp(a * x) + exp(2 * a * x), x, [x])
    >>> e.subs(d, symbols("D"))
    D**2 + D
    """
    parts = []
    for a in e.atoms(exp):
        q = cancel(a.args[0] / v)
        if not (q.is_Rational or q.has(*coordinates) or q.has(v)):
            parts.append((a, v, q))
    replacements: dict[Basic, Expr] = {}
    new: list[Symbol] = []
    for _, _, members in commensurable_families(parts):
        d = Dummy(positive=True)
        new.append(d)
        for a, k in members:
            replacements[a] = d**k
    return e.xreplace(replacements), new


def _identity_coefficients(
    e: Expr, coordinates: Sequence[Basic], unknowns: Sequence[Basic]
) -> tuple[list[Expr], str]:
    """The conditions for e = 0 identically in the coordinates: e as a
    polynomial in the coordinates and in the other functions of them (each
    replaced by a new symbol), its coefficients. Roots of a coordinate v are
    written with one new variable (v = s**L), exponentials exp(c*v) as
    powers of exp(v), so that they are not taken as independent. Treating
    related functions (log(v), u**a) as independent can only give more
    conditions, so the solutions remain solutions. Where e is no
    polynomial in them, its values at random points.

    >>> from sympy import exp, symbols
    >>> x, a, b = symbols("x a b")
    >>> _identity_coefficients(a * x**2 + b * x + a - b, [x], [a, b])
    ([a, b, a - b], 'split')
    >>> _identity_coefficients(a * exp(x) + b * exp(2 * x), [x], [a, b])
    ([b, a], 'split')
    """
    fast = _in_symengine(sympify(e), "expand")
    e = sympify(expand_power_exp(expand(e) if fast is None else fast))
    # functions of the coordinates that are no unknowns (an arbitrary f(x) of
    # the equation, its derivatives) first, so that v = s**L does not reach
    # into them
    opaque = {
        a: Dummy()
        for a in sorted(
            (a for a in e.atoms(AppliedUndef, Derivative, Subs) if a.has(*coordinates)),
            key=lambda a: -a.count_ops(),
        )
    }
    e = e.xreplace(opaque)
    variables: list[Basic] = []
    for v in coordinates:
        exponents = [p.exp for p in e.atoms(Pow) if p.base == v and p.exp.is_Rational]
        lcm = ilcm(1, 1, *[r.q for r in exponents])
        if lcm > 1:
            w = Dummy(positive=True)
            e = powsimp(e.xreplace({v: w**lcm}), force=True)
            v = w
        e_v = Dummy(positive=True)
        replaced: Basic = e.replace(
            lambda a, v=v: isinstance(a, exp) and (a.args[0] / v).is_Rational,
            lambda a, v=v, e_v=e_v: e_v ** (a.args[0] / v),
        )
        variables.append(v)
        if replaced != e:
            variables.append(e_v)
            # pylint infers sympify's result as an array, depending on the run
            e = replaced  # pylint: disable=redefined-variable-type
        e, exponentials = _common_exponentials(e, v, coordinates)
        variables += exponentials
    e, powers = _common_powers(e, variables)
    e = _sines(e)
    fast = _in_symengine(e, "numerator")
    numerator: Basic = numer(together(e)) if fast is None else fast
    if numerator == 0:
        return [], "vanishes"
    atoms = [
        a
        for a in numerator.atoms(Function, Pow, Derivative, Subs)
        if a.has(*variables)
        and not (isinstance(a, Pow) and a.exp.is_Integer and a.base in variables)
    ]
    replacements = {a: Dummy() for a in sorted(atoms, key=lambda a: -a.count_ops())}
    polynomial = expand(numerator.xreplace(replacements))
    generators = [*variables, *powers, *opaque.values(), *replacements.values()]
    try:
        coefficients = Poly(polynomial, *generators).coeffs()
        if not any(c.has(*generators) for c in coefficients):
            return coefficients, "split"
    except PolynomialError:
        pass
    # not a polynomial in them: e is linear in the unknowns, so its values at
    # random points are linear conditions (the result is verified at the end)
    rng = random.Random(len(unknowns))
    samples = []
    for _ in range(len(unknowns) + 3):
        point = {g: Rational(rng.randint(1, 97), rng.randint(1, 13)) for g in generators}
        samples.append(expand(polynomial.xreplace(point)))
    return [c for c in samples if c != 0 and not c.has(*generators)], "sampled"


def _substituted(
    e: Expr,
    components: dict[Expr, Expr],
    substitution: dict[Any, Lambda],
    derivatives: dict[Expr, Expr],
) -> Expr:
    """e with the unknown functions (keys of components) and their
    derivatives replaced by the components and their derivatives, computed
    once per derivative (derivatives is the cache); subs and doit where a
    derivative is not of an unknown function itself (Subs, nested).

    >>> from sympy import Function, Lambda, symbols
    >>> x, a, b = symbols("x a b")
    >>> X = Function("X")(x)
    >>> _substituted(X.diff(x, 2) + X, {X: a * x**2 + b}, {X.func: Lambda((x,), a * x**2 + b)}, {})
    a*x**2 + 2*a + b
    """
    if e.atoms(Subs):
        return e.subs(substitution).doit()
    if _symengine is not None and os.environ.get("DELIERIUM_SYMENGINE", "1") != "0":
        fast = _substituted_symengine(e, components, derivatives)
        if fast is not None:
            return fast
    replacements: dict[Expr, Expr] = {}
    for d in e.atoms(Derivative):
        if d.expr not in components:
            return e.subs(substitution).doit()
        if d not in derivatives:
            derivatives[d] = diff(components[d.expr], *d.variable_count)
        replacements[d] = derivatives[d]
    replaced = e.xreplace(replacements).xreplace(components)
    if replaced.has(*(f.func for f in components)):
        return e.subs(substitution).doit()
    return replaced


def _in_symengine(e: Expr, operation: str) -> Expr | None:
    """e expanded (operation "expand") or its numerator (operation
    "numerator", of e as one fraction) computed in SymEngine; the Dummy
    symbols mapped to plain symbols and back (SymEngine keeps neither their
    identity nor their assumptions). None without SymEngine or where it
    cannot convert e."""
    if _symengine is None or os.environ.get("DELIERIUM_SYMENGINE", "1") == "0":
        return None
    dummies = {d: Symbol(f"_se_dummy_{k}") for k, d in enumerate(e.atoms(Dummy))}
    back = {v: d for d, v in dummies.items()}
    try:
        se_e = _symengine.sympify(e.xreplace(dummies))
        if operation == "expand":
            result = _symengine.expand(se_e)
        else:
            result = _symengine.expand(se_e.as_numer_denom()[0])
        return sympify(result).xreplace(back)
    except (RuntimeError, TypeError, NotImplementedError, SympifyError):
        return None


def _substituted_symengine(
    e: Expr, components: dict[Expr, Expr], derivatives: dict[Any, Any]
) -> Expr | None:
    """_substituted in SymEngine: the components and their derivatives
    converted, differentiated and e expanded there, converted back once;
    None where SymEngine cannot convert (the SymPy path then)."""
    try:
        if "symengine" not in derivatives:
            derivatives["symengine"] = {
                _symengine.sympify(f): _symengine.sympify(c) for f, c in components.items()
            }
        se_components = derivatives["symengine"]
        replacements = {}
        for d in e.atoms(Derivative):
            if d.expr not in components:
                return None
            key = ("symengine", d)
            if key not in derivatives:
                c = se_components[_symengine.sympify(d.expr)]
                for v, n in d.variable_count:
                    c = c.diff(_symengine.sympify(v), int(n))
                derivatives[key] = c
            replacements[_symengine.sympify(d)] = derivatives[key]
        se_e = _symengine.sympify(e).xreplace(replacements).xreplace(se_components)
        return sympify(_symengine.expand(se_e))
    except (RuntimeError, TypeError, NotImplementedError, SympifyError):
        return None


def _linear_matrix(rows: Sequence[Expr], unknowns: Sequence[Basic]) -> Matrix:
    """The coefficient matrix of the rows, expanded and linear homogeneous
    in the unknowns: one pass over the terms; coeff per unknown for a row
    with a term not of one unknown.

    >>> from sympy import symbols
    >>> a, b, c = symbols("a b c")
    >>> _linear_matrix([2 * a + c * b, b - a], [a, b])
    Matrix([
    [ 2, c],
    [-1, 1]])
    """
    index = {u: i for i, u in enumerate(unknowns)}
    known = set(index)
    entries = []
    for r in rows:
        row = [S.Zero] * len(unknowns)
        for term in Add.make_args(r):
            found = term.free_symbols & known
            if len(found) != 1:
                row = [r.coeff(u) for u in unknowns]
                break
            (u,) = found
            row[index[u]] += term.xreplace({u: S.One})
        entries.append(row)
    return Matrix(entries)


def _nullspace(matrix: Matrix) -> list[Matrix]:
    """A basis of the null space, by exact row reduction over the field of
    the entries (rationals or rational functions in the parameters,
    DomainMatrix); Matrix.nullspace with simplify where the entries are not
    in such a field (sqrt, exp of parameters).

    >>> from sympy import Matrix, symbols
    >>> a = symbols("a")
    >>> _nullspace(Matrix([[1, a, 0], [0, 0, 1]]))
    [Matrix([
    [-a],
    [ 1],
    [ 0]])]
    """
    try:
        dm = DomainMatrix.from_Matrix(matrix).to_field()
    except (CoercionFailed, NotImplementedError, ValueError):
        return matrix.nullspace(simplify=True)
    if not (dm.domain.is_QQ or dm.domain.is_FractionField or dm.domain.is_ZZ):
        return matrix.nullspace(simplify=True)
    reduced, pivots = dm.rref()
    rows = reduced.to_Matrix()
    basis = []
    for free in (j for j in range(matrix.cols) if j not in pivots):
        # as Matrix.nullspace: the free variable 1, the other free ones 0
        vector = [S.Zero] * matrix.cols
        vector[free] = S.One
        for i, p in enumerate(pivots):
            vector[p] = -rows[i, free]
        basis.append(Matrix(vector))
    return basis


def _tracer(trace: bool | int) -> Callable[..., None]:
    """A function printing its arguments if trace is at least its level.

    >>> out = _tracer(1)
    >>> out("shown")
    shown
    >>> out("only with trace=2", 2)
    """
    level = int(trace)

    def out(message: str, at: int = 1) -> None:
        if level >= at:
            print(message, flush=True)

    return out


def ansatz_generators(  # pylint: disable=too-many-arguments,too-many-locals
    system: Sequence[Expr],
    infinitesimals: Sequence[Expr],
    coordinates: Sequence[Basic],
    degree: int,
    functions: Sequence[Expr] = (),
    function_degree: int = 2,
    trace: bool | int = False,
    *,
    constants: Sequence[Symbol] = (),
    result: Sequence[Expr] | None = None,
) -> list[tuple[Expr, ...]]:
    """The solutions of the linear determining equations system in the
    unknown functions infinitesimals (each of some of the coordinates) of
    the form: linear combinations of the monomials of degree <= degree in
    their variables times the monomials of degree <= function_degree in the
    functions of them. A basis of them, each a tuple with one component per
    infinitesimal; or, with result given (expressions in the unknown
    functions and the unknown constants), per expression of result.

    trace (1 or True): print the size of the ansatz and of the linear
    system, its rank and the number of solutions; 2: also every determining
    equation with its conditions and the solutions.

    >>> from sympy import Function, symbols, diff
    >>> x, y = symbols("x y")
    >>> X, Y = Function("X")(x, y), Function("Y")(x, y)
    >>> ansatz_generators([diff(X, y), diff(Y, y), diff(X, x)], [X, Y], [x, y], 1)
    [(1, 0), (0, 1), (0, x)]
    >>> _ = ansatz_generators([diff(X, y), diff(Y, y), diff(X, x)], [X, Y], [x, y], 1, trace=True)
    ansatz: degree 1, functions [], 3 monomials, 6 unknowns
      3 equations -> 3 conditions (split 3); rank 3 -> 3 solutions (... s)
    """
    out = _tracer(trace)
    start = time.time()
    # the ansatz monomials of each infinitesimal, in its own variables
    bases: dict[Expr, list[Expr]] = {}
    for f in infinitesimals:
        variables = [v for v in coordinates if v in f.args]
        own = [g for g in functions if g.free_symbols & set(coordinates) <= set(variables)]
        basis: list[Expr] = []
        for g in _monomials(own, function_degree):
            for m in _monomials(variables, degree):
                gm = expand(powsimp(g * m))
                if gm != 0 and gm not in basis:
                    basis.append(gm)
        bases[f] = basis
    # each infinitesimal a linear combination with unknown constants
    unknowns = {f: [Dummy() for _ in bases[f]] for f in infinitesimals}
    components = {
        f: sum(c * m for c, m in zip(unknowns[f], bases[f], strict=True)) for f in infinitesimals
    }
    substitution = {f.func: Lambda(f.args, components[f]) for f in infinitesimals}
    flat = [c for f in infinitesimals for c in unknowns[f]] + list(constants)
    sizes = sorted({len(b) for b in bases.values()})
    out(
        f"ansatz: degree {degree}, functions {list(functions)}, "
        f"{sizes[0] if len(sizes) == 1 else sizes} monomials, {len(flat)} unknowns"
    )
    # every determining equation, identically zero in the coordinates: linear
    # conditions on the unknown constants
    rows = []
    how: Counter[str] = Counter()
    derivatives: dict[Expr, Expr] = {}
    for k, e in enumerate(system):
        conditions, method = _identity_coefficients(
            _substituted(e, components, substitution, derivatives), coordinates, flat
        )
        how[method] += 1
        rows += [expand(r) for r in conditions]
        out(f"    equation {k}: {e}  ->  {len(conditions)} conditions ({method})", 2)
    matrix = _linear_matrix(rows, flat) if rows else Matrix.zeros(1, len(flat))
    targets = (
        [components[f] for f in infinitesimals]
        if result is None
        else [r.subs(substitution).doit() for r in result]
    )
    # the null space: one solution per basis vector
    solutions: list[tuple[Expr, ...]] = []
    for vector in _nullspace(matrix):
        values = dict(zip(flat, vector, strict=True))
        solutions.append(tuple(simplify(sympify(c).xreplace(values)) for c in targets))
    solutions = linearly_independent(solutions, coordinates)
    methods = ", ".join(f"{m} {n}" for m, n in sorted(how.items()))
    out(
        f"  {len(system)} equations -> {len(rows)} conditions ({methods}); "
        f"rank {len(flat) - len(solutions)} -> {len(solutions)} solutions "
        f"({time.time() - start:.1f} s)"
    )
    for g in solutions:
        out(f"    {g}", 2)
    return solutions


def linearly_independent(
    generators: Sequence[Sequence[Expr]], coordinates: Sequence[Basic], seed: int = 0
) -> list[tuple[Expr, ...]]:
    """The generators (tuples of expressions in the coordinates and
    parameters) that are linearly independent over the constants of the ones
    before them, in their order: their values (to 60 digits) at random points
    of the coordinates, with random values of the parameters, as rows of a
    matrix, those that raise its rank. Functions with relations
    (sin(x)**2 + cos(x)**2 = 1) make ansatz solutions dependent.

    >>> from sympy import cos, sin, symbols
    >>> x, a = symbols("x a")
    >>> linearly_independent([(1, 0), (sin(x) ** 2, 0), (cos(x) ** 2, 0), (a, 0), (0, x)], [x])
    [(1, 0), (sin(x)**2, 0), (0, x)]
    """
    candidates = [tuple(sympify(c) for c in g) for g in generators]
    symbols = sorted(set().union(*(c.free_symbols for g in candidates for c in g)), key=str)
    rng = random.Random(seed)

    def value() -> Any:
        return mpmath.mpf(rng.randint(50, 300)) / 100

    parameters = {v: value() for v in symbols if v not in coordinates}
    points = [
        [parameters[v] if v in parameters else value() for v in symbols]
        for _ in range(len(candidates) + 2)
    ]
    kept: list[tuple[Expr, ...]] = []
    with mpmath.workdps(60):
        tolerance = mpmath.mpf(10) ** -40
        basis: list[tuple[int, list[Any]]] = []
        for g in candidates:
            try:
                functions = [lambdify(symbols, c, "mpmath") for c in g]
                row = [mpmath.mpc(f(*p)) for p in points for f in functions]
            # not numeric (f(x), psi'(x) has no printer): keep it
            except (NameError, NotImplementedError, TypeError, ValueError):
                kept.append(g)
                continue
            size = max((abs(r) for r in row), default=0)
            for pivot, b in basis:
                factor = row[pivot] / b[pivot]
                row = [r - factor * w for r, w in zip(row, b, strict=True)]
            if max((abs(r) for r in row), default=0) <= tolerance * size:
                continue  # zero or dependent on the ones before
            pivot = max(enumerate(row), key=lambda entry: abs(entry[1]))[0]
            basis.append((pivot, row))
            kept.append(g)
    return kept


def candidate_functions(
    coordinates: Sequence[Basic], system: Sequence[Expr] = ()
) -> list[list[Expr]]:
    """Families of functions that often occur in generators, for each
    coordinate v: [log v], [sqrt v, 1/v], [exp v, exp(-v)], [sin v, cos v];
    with function_degree 2 also their squares and products (log(v)**2,
    1/sqrt(v), exp(2v), sin(v) cos(v), ...). Those the system points to come
    first: a negative or fractional power of v ([sqrt v, 1/v], and [log v],
    which integrates 1/v), log(v), exp(c v), sin, cos; with exp(a v) in the
    system, a symbolic, also [exp(a v), exp(-a v)]. Denominators are cleared in the
    determining equations: 1/v shows as a power of v in some terms of an
    equation but not in others.

    >>> from sympy import exp, symbols
    >>> x, a = symbols("x a")
    >>> candidate_functions([x])
    [[log(x)], [sqrt(x), 1/x], [exp(x), exp(-x)], [sin(x), cos(x)]]
    >>> candidate_functions([x], [exp(a * x)])[0]
    [exp(a*x), exp(-a*x)]
    """
    families: list[tuple[int, list[Expr]]] = []
    atoms: set[Basic] = set().union(*(e.atoms(Pow, log, exp, sin, cos) for e in system))
    for v in coordinates:
        w = sympify(v)
        powers = _divides_unevenly(w, system) or any(
            isinstance(a, Pow) and a.base == w and not (a.exp.is_Integer and a.exp > 0)
            for a in atoms
        )
        logs = any(isinstance(a, log) and a.has(w) for a in atoms)
        exps = any(isinstance(a, exp) and a.has(w) for a in atoms)
        trigs = any(isinstance(a, (sin, cos)) and a.has(w) for a in atoms)
        rates: list[Expr] = []  # exp(a*v), a symbolic: a common unit of the a
        for q in {cancel(a.args[0] / w) for a in atoms if isinstance(a, exp)}:
            if q.is_Rational or q.has(*coordinates):
                continue
            k = next((k for k, r in enumerate(rates) if (q / r).is_Rational), None)
            if k is None:
                rates.append(q)
            else:
                rates[k] = rates[k] / Rational(q / rates[k]).q
        families += [(0, [exp(q * w), exp(-q * w)]) for q in sorted(rates, key=str)]
        families += [
            (0 if powers or logs else 1, [log(w)]),
            (0 if powers else 1, [sqrt(w), 1 / w]),
            (0 if exps else 1, [exp(w), exp(-w)]),
            (0 if trigs else 1, [sin(w), cos(w)]),
        ]
    if exponentials := _characteristic_exponentials(coordinates, system):
        families.append((0, exponentials))
    return [family for _, family in sorted(families, key=lambda f: f[0])]


def _characteristic_exponentials(
    coordinates: Sequence[Basic], system: Sequence[Expr]
) -> list[Expr]:
    """exp(a1 v1 + a2 v2 + ...) for the solutions (a1, a2, ...) of the
    characteristic equations of the equations of the system that are linear,
    homogeneous and with constant coefficients in one unknown function of
    several coordinates (exp(x + t), exp(x - t) for F_tt = F_x, F_xt = F_t,
    F_xx = F_x); [] if there are none or infinitely many.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> F = Function("F")(x, t)
    >>> system = [F.diff(t, 2) - F.diff(x), F.diff(x, t) - F.diff(t), F.diff(x, 2) - F.diff(x)]
    >>> _characteristic_exponentials([x, t], system)
    [exp(-t + x), exp(t + x)]
    """
    result: list[Expr] = []
    for f, equations in _homogeneous_by_function(coordinates, system).items():
        variables = [v for v in f.args if v in coordinates]
        rates = [Dummy() for _ in variables]
        trial = exp(sum(a * v for a, v in zip(rates, variables, strict=True)))
        characteristic = [expand(cancel(e.subs(f, trial).doit() / trial)) for e in equations]
        characteristic = [c for c in characteristic if not c.has(*coordinates, AppliedUndef)]
        if not characteristic:
            continue
        try:
            solutions = solve(characteristic, rates, dict=True)
        except (NotImplementedError, ValueError, TypeError):
            continue
        for solution in solutions:
            if len(solution) != len(rates) or any(r.has(*rates) for r in solution.values()):
                return []  # a family of solutions, no finite list
            exponent = sum(solution[r] * v for r, v in zip(rates, variables, strict=True))
            if exponent != 0:
                result.append(exp(exponent))
    return sorted(set(result), key=str)


def _homogeneous_by_function(
    coordinates: Sequence[Basic], system: Sequence[Expr]
) -> dict[Expr, list[Expr]]:
    """The homogeneous equations of the system in a single unknown function
    of at least two coordinates, by that function.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> F, G = Function("F")(x, t), Function("G")(x)
    >>> _homogeneous_by_function([x, t], [F.diff(x) - F, F.diff(t) + 1, G.diff(x)])
    {F(x, t): [-F(x, t) + Derivative(F(x, t), x)]}
    """
    by_function: dict[Expr, list[Expr]] = {}
    for e in system:
        functions = {f for f in e.atoms(AppliedUndef) if f.has(*coordinates)}
        if len(functions) == 1:
            (f,) = functions
            if sum(v in coordinates for v in f.args) >= 2 and e.subs(f, 0).doit() == 0:
                by_function.setdefault(f, []).append(e)
    return by_function


def _divides_unevenly(v: Basic, system: Sequence[Expr]) -> bool:
    """Whether in an equation of the system v divides some terms but not all:
    the equation divided by v has a pole at v = 0.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> _divides_unevenly(x, [x * X + 1]), _divides_unevenly(x, [x * X + x])
    (True, False)
    """
    for e in system:
        powers = set()
        for term in Add.make_args(expand(e)):
            power = 0
            for factor in Mul.make_args(term):
                base, exponent = factor.as_base_exp()
                if base == v and exponent.is_Integer:
                    power += int(exponent)
            powers.add(power)
        if len(powers) > 1:
            return True
    return False


def _satisfies(
    system: Sequence[Expr], infinitesimals: Sequence[Expr], generator: Sequence[Expr]
) -> bool:
    """Whether the generator (one component per infinitesimal) solves the system.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> _satisfies([X.diff(x, 2)], [X], [1 + x]), _satisfies([X.diff(x, 2)], [X], [x**2])
    (True, False)
    """
    substitution = {
        f.func: Lambda(f.args, c) for f, c in zip(infinitesimals, generator, strict=True)
    }
    return all(simplified_residue(e.subs(substitution).doit()) == 0 for e in system)


type _Attempt = Callable[[int, Sequence[Expr]], list[tuple[Expr, ...]]]


def _search(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    attempt: _Attempt,
    system: Sequence[Expr],
    coordinates: Sequence[Basic],
    dimension: Any,
    max_degree: int,
    functions: Sequence[Expr] | None,
    trace: bool | int,
) -> list[tuple[Expr, ...]]:
    """attempt (an ansatz of a degree, with functions) with increasing degree
    up to max_degree, until dimension many are found. Without functions
    given, monomials first, then the families of candidate_functions one by
    one (those the system points to first, each with increasing degree),
    and finally those that helped, together.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> def attempt(degree, extra):
    ...     return ansatz_generators([X.diff(x, 2)], [X], [x], degree, extra)
    >>> _search(attempt, [X.diff(x, 2)], [x], 2, 3, None, False)
    [(1,), (x,)]
    """
    out = _tracer(trace)
    found: list[tuple[Expr, ...]] = []
    extra = list(functions) if functions is not None else []
    for degree in range(1, max_degree + 1):
        found = attempt(degree, extra)
        if len(found) >= dimension:
            out(f"-> {len(found)} = dimension: done")
            return found
    if functions is not None:
        out("-> functions given: no further search")
        return found
    if not system:
        return found
    out(f"-> {len(found)} < dimension {dimension}: trying functions of the coordinates")
    return _search_functions(attempt, system, coordinates, dimension, max_degree, found, trace)


def _search_functions(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    attempt: _Attempt,
    system: Sequence[Expr],
    coordinates: Sequence[Basic],
    dimension: Any,
    max_degree: int,
    found: list[tuple[Expr, ...]],
    trace: bool | int,
) -> list[tuple[Expr, ...]]:
    """The families of candidate_functions one by one, each with increasing
    degree, then those that helped together; for a finite dimension not
    reached, those with increasing degree beyond max_degree (up to twice
    it, until two degrees in a row find nothing new), where the ansatz
    raises the powers of the functions too: 1/x**4 (#166).

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> def attempt(degree, extra):
    ...     return ansatz_generators([X.diff(x) - X], [X], [x], degree, extra)
    >>> _search_functions(attempt, [X.diff(x) - X], [x], 1, 1, [], False)
    [(exp(x),)]
    """
    out = _tracer(trace)
    helpful: list[Expr] = []
    for family in candidate_functions(coordinates, system):
        more = found
        # an infinite algebra never stops early: only the highest degree
        for degree in range(1 if dimension != oo else max_degree, max_degree + 1):
            result = attempt(degree, family)
            if len(result) > len(more):
                more = result
            if len(more) >= dimension:
                break
        if len(more) > len(found):
            helpful += family
            out(f"-> {family} helps: {len(more)} > {len(found)}")
            if len(more) >= dimension:
                out(f"-> {len(more)} = dimension: done")
                return more
    if not helpful:
        out("-> no family of functions helps")
        return found
    out(f"-> combining the families that helped: {helpful}")
    more = attempt(max_degree, helpful)
    best = more if len(more) > len(found) else found
    stale = 0
    for degree in range(max_degree + 1, 2 * max_degree + 1):
        if dimension == oo or len(best) >= dimension or stale == 2:
            break
        out(f"-> {len(best)} < dimension {dimension}: degree {degree}")
        result = attempt(degree, helpful)
        best, stale = (result, 0) if len(result) > len(best) else (best, stale + 1)
    return best


# --------------------------------------------------------------------------
# Helpers of the steps

_FAST_HINTS = (
    "1st_linear",
    "nth_linear_constant_coeff_homogeneous",
    "nth_linear_constant_coeff_undetermined_coefficients",
    "nth_linear_euler_eq_homogeneous",
    "nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients",
    "separable",
    "nth_algebraic",
)


class _Names:
    """Fresh names for the new unknown functions F1, F2, ... and constants
    c1, c2, ..., not used in the system."""

    def __init__(self, system: Sequence[Expr]) -> None:
        """The names already used in the system.

        >>> from sympy import Function, Symbol, symbols
        >>> x = symbols("x")
        >>> sorted(_Names([Function("F1")(x) + Symbol("c1")]).used)
        ['F1', 'c1', 'x']
        """
        self.used = {str(s) for e in system for s in e.free_symbols} | {
            a.func.__name__ for e in system for a in e.atoms(AppliedUndef)
        }
        self.count = 0

    def fresh(self, prefix: str) -> str:
        """A new name: prefix and a number, not used before.

        >>> from sympy import Function, Symbol, symbols
        >>> names = _Names([Function("F1")(symbols("x")) + Symbol("c1")])
        >>> names.fresh("F"), names.fresh("c"), names.fresh("F")
        ('F2', 'c3', 'F4')
        """
        while True:
            self.count += 1
            name = f"{prefix}{self.count}"
            if name not in self.used:
                self.used.add(name)
                return name


def _one_term(
    e: Expr, functions: Sequence[Expr], constants: Sequence[Symbol] = ()
) -> tuple[Expr, dict[Basic, int]] | None:
    """(g, orders) if e is c * (a derivative of the unknown g) with c free of
    the unknowns (functions and constants: c3 * g' = 0 does not give g' = 0),
    orders the derivative's order per variable (empty for g itself); None
    otherwise.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> c1 = symbols("c1")
    >>> (
    ...     _one_term(3 * X.diff(x, 2), [X]),
    ...     _one_term(X.diff(x) + X, [X]),
    ...     _one_term(c1 * X, [X], [c1]),
    ... )
    ((X(x), {x: 2}), None, None)
    """
    terms = Add.make_args(expand(e))
    if len(terms) != 1 or terms[0].has(*constants):
        return None
    unknown_parts = [f for f in Mul.make_args(terms[0]) if any(f.has(g) for g in functions)]
    if len(unknown_parts) != 1:
        return None
    part = unknown_parts[0]
    if part in functions:
        return part, {}
    if isinstance(part, Derivative) and part.expr in functions:
        orders: dict[Basic, int] = {}
        for v, n in part.variable_count:
            orders[v] = orders.get(v, 0) + int(n)
        return part.expr, orders
    return None


def _integration(
    g: Expr, orders: dict[Basic, int], state: "SolverState"
) -> tuple[Expr, list[Expr]]:
    """The general solution of d^orders g = 0: the sum over the variables v
    of polynomials of degree < orders[v] in v with coefficients new functions
    of the other arguments of g (constants if there are none).

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> Y = Function("Y")(x, y)
    >>> state = SolverState([Y.diff(x, 2)], [Y], [x, y])
    >>> _integration(Y, {x: 2}, state)
    (x*F2(y) + F1(y), [F1(y), F2(y)])
    """
    args = list(g.args)
    new: list[Expr] = []
    solution: Expr = S.Zero
    for v, n in orders.items():
        rest = [a for a in args if a != v]
        for p in range(n):
            h = state.fresh_function(rest)
            new.append(h)
            solution += v**p * h
    return solution, new


def _sines(e: Expr) -> Expr:
    """e with sin(n*t), cos(n*t) (n > 1 an integer) expanded and cos(t)**n
    (n >= 2) as a polynomial in sin(t), times cos(t) for odd n: sin(t) and
    cos(t) are then independent as polynomial generators, so that splitting
    by them does not give conditions that are not there (sin**2 + cos**2 - 1
    split as 1, 1, -1).

    >>> from sympy import cos, sin, symbols
    >>> x = symbols("x")
    >>> _sines(2 * sin(x) ** 2 + 2 * cos(x) ** 2 + cos(x) ** 3).expand()
    -sin(x)**2*cos(x) + cos(x) + 2
    >>> _sines(cos(2 * x) + 2 * sin(x) ** 2).expand()
    1
    """

    def multiple(f: Expr) -> bool:
        if not isinstance(f, (sin, cos)):
            return False
        n, _ = f.args[0].as_coeff_Mul()
        return bool(n.is_Integer and n > 1)

    e = cast(Expr, e.replace(multiple, expand_trig))

    def power(base: Expr, n: int) -> Expr:
        t = base.args[0]
        return (1 - sin(t) ** 2) ** (n // 2) * cos(t) ** (n % 2)

    return cast(
        Expr,
        e.replace(
            lambda f: (
                isinstance(f, Pow) and isinstance(f.base, cos) and f.exp.is_Integer and f.exp >= 2
            ),
            lambda f: power(f.base, int(f.exp)),
        ),
    )


def _split_free(e: Expr, functions: Sequence[Expr], coordinates: Sequence[Basic]) -> list[Expr]:
    """e = 0 split by the coordinates none of its unknowns depends on (as
    polynomial coefficients, functions of them taken as independent); [e]
    if it cannot be split.

    >>> from sympy import Function, symbols
    >>> x, y = symbols("x y")
    >>> Y = Function("Y")(x, y)
    >>> state = SolverState([Y.diff(x, 2)], [Y], [x, y])
    >>> G = Function("G")(x)
    >>> _split_free(G * y + G.diff(x), [G], [x, y]), _split_free(x * Y + Y, [Y], [x, y])
    ([G(x), Derivative(G(x), x)], [x*Y(x, y) + Y(x, y)])
    """
    unknowns = [f for f in functions if e.has(f.func)]
    occurring = set()
    for a in e.atoms(AppliedUndef):
        if a.func in {f.func for f in unknowns}:
            occurring |= a.free_symbols
    free = [v for v in coordinates if v not in occurring and e.has(v)]
    if not free:
        return [e]
    common, powers = _common_powers(e, free)
    numerator = numer(together(_sines(common)))
    atoms = [
        a
        for a in numerator.atoms(Function, Pow)
        if a.has(*free)
        and not a.has(*[f.func for f in unknowns])
        and not (isinstance(a, Pow) and a.exp.is_Integer and a.base in free)
    ]
    replacements = {a: Dummy() for a in sorted(atoms, key=lambda a: -a.count_ops())}
    polynomial = expand(numerator.xreplace(replacements))
    gens = [*free, *powers, *replacements.values()]
    try:
        coefficients = Poly(polynomial, *gens).coeffs()
    except PolynomialError:
        return [e]
    if any(c.has(*gens) for c in coefficients):
        return [e]
    return [c for c in coefficients if c != 0]


def _substitute(e: Expr, substitution: dict[Any, Lambda]) -> Expr:
    """e with the substitution, its numerator expanded.

    >>> from sympy import Function, Lambda, symbols
    >>> x = symbols("x")
    >>> X = Function("X")(x)
    >>> _substitute(X.diff(x) / x, {X.func: Lambda(x, x**2)})
    2
    """
    return expand(numer(together(e.subs(substitution).doit())))


def _cleaned(system: Sequence[Expr]) -> list[Expr]:
    """The numerators of the equations, without zeros and duplicates (up to sign).

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _cleaned([2 * x, -2 * x, 0, x / (x + 1)])
    [2*x, x]
    """
    result: list[Expr] = []
    for e in system:
        e = expand(numer(together(e)))
        if e != 0 and e not in result and -e not in result:
            result.append(e)
    return result


def _powers_of_logs(e: Expr) -> Expr:
    """e with exp(c*log(v)) as v**c, the form the other steps use: dsolve
    writes y**a as exp(a*log(y)), and the two would split as independent
    functions.

    >>> from sympy import exp, log, symbols
    >>> x, y, a = symbols("x y a")
    >>> _powers_of_logs(exp(a * log(y) + x) - exp(-a * log(y)))
    y**a*exp(x) - 1/y**a
    """

    def powers(argument: Expr) -> Expr:
        factors, rest = [], []
        for term in Add.make_args(argument):
            c, f = term.as_independent(log, as_Add=False)
            if isinstance(f, log):
                factors.append(f.args[0] ** c)
            else:
                rest.append(term)
        return Mul(*factors) * exp(Add(*rest))

    return cast(
        Expr,
        e.replace(lambda f: isinstance(f, exp) and f.args[0].has(log), lambda f: powers(f.args[0])),
    )


def _ode_solution(
    e: Expr, functions: Sequence[Expr], state: "SolverState"
) -> tuple[Expr, Expr, list[Symbol]] | None:
    """(g, solution, new constants) if e is a linear ODE in a single unknown
    g of one variable (constants may occur) that a fast dsolve method
    solves without integrals; None otherwise.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([X.diff(x) - X], [X], [x])
    >>> _ode_solution(X.diff(x) - X, [X], state)
    (X(x), c1*exp(x), [c1])
    """
    present = [f for f in functions if e.has(f.func)]
    if len(present) != 1 or len(present[0].args) != 1:
        return None
    g = present[0]
    try:
        hints = classify_ode(e, g)
    except (NotImplementedError, ValueError, TypeError, IndexError):
        return None
    for hint in hints:
        if hint not in _FAST_HINTS:
            continue
        try:
            solution = dsolve(e, g, hint=hint)
        except (NotImplementedError, ValueError, TypeError, IndexError):
            continue
        # symbolic roots split into re() and im() as if the parameters were
        # complex (y**re(a)*sin(log(y)*Abs(im(a))) for roots 1, a): left to
        # solve_euler_ode, which keeps y**a
        if isinstance(solution, list) or solution.rhs.has(Integral, re, im, Abs, arg):
            continue
        # generic parameters: the first case of a Piecewise (a != 0)
        rhs = _powers_of_logs(generic_case(solution.rhs))
        constants = sorted(
            (s for s in rhs.free_symbols if s.name.startswith("C") and s not in e.free_symbols),
            key=str,
        )
        # the equation is linear: its solutions are linear in the constants,
        # but a hint may hide them (exp(a*(C1 + x)) from separable)
        if any(diff(rhs, c).has(*constants) for c in constants):
            continue
        new = [state.fresh_constant() for _ in constants]
        return g, rhs.xreplace(dict(zip(constants, new, strict=True))), new
    return None


# --------------------------------------------------------------------------
# The solver: a list of steps, applied to a SolverState one after the other.


class SolverState:  # pylint: disable=too-many-instance-attributes
    """What a step of the solver works on.

    system: the remaining linear equations (each = 0)
    functions: the remaining unknown functions, each of some coordinates
    constants: the remaining unknown constants
    infinitesimals: the infinitesimals in terms of these unknowns
    coordinates, dimension: of the symmetry algebra (dimension oo if
        infinite or unknown)
    generators: None until a step finds them; setting it ends the solver
    history: what the steps did, one line each

    Steps change the state by substitute() (an unknown by an expression in
    new unknowns from fresh_function, fresh_constant) or by setting
    generators, and report with log()."""

    def __init__(
        self,
        system: Sequence[Expr],
        infinitesimals: Sequence[Expr],
        coordinates: Sequence[Basic],
        dimension: Any = oo,
        trace: bool | int = False,
    ) -> None:
        """The system (cleaned), its unknowns and the infinitesimals in them.

        >>> from sympy import Function, symbols
        >>> x, y, a, b = symbols("x y a b")
        >>> X = Function("X")(x)
        >>> state = SolverState([X.diff(x, 2)], [X], [x], dimension=2)
        >>> state.system, state.functions, state.generators
        ([Derivative(X(x), (x, 2))], [X(x)], None)
        """
        self.system: list[Expr] = _cleaned(system)
        self.functions: list[Expr] = list(infinitesimals)
        self.constants: list[Symbol] = []
        self.infinitesimals: list[Expr] = list(infinitesimals)
        self.coordinates: list[Basic] = list(coordinates)
        self.dimension = dimension
        self.generators: list[tuple[Expr, ...]] | None = None
        self.history: list[str] = []
        self.trace = trace
        self._out = _tracer(trace)
        self._names = _Names(system)

    def log(self, message: str, level: int = 1) -> None:
        """Record message (level 1) and print it if trace is at least level.

        >>> from sympy import Function, symbols
        >>> x, y, a, b = symbols("x y a b")
        >>> X = Function("X")(x)
        >>> state = SolverState([X.diff(x, 2)], [X], [x])
        >>> state.log("a step")
        >>> state.history
        ['a step']
        """
        if level <= 1:
            self.history.append(message)
        self._out(message, level)

    def fresh_function(self, arguments: Sequence[Basic]) -> Expr:
        """A new unknown function of arguments (a new constant if there are
        none); substitute() adds it to the unknowns.

        >>> from sympy import Function, symbols
        >>> x, y, a, b = symbols("x y a b")
        >>> X = Function("X")(x)
        >>> state = SolverState([X.diff(x, 2)], [X], [x])
        >>> state.fresh_function([x]), state.fresh_function([])
        (F1(x), c2)
        """
        if not arguments:
            return self.fresh_constant()
        return Function(self._names.fresh("F"))(*arguments)  # pylint: disable=not-callable

    def fresh_constant(self) -> Symbol:
        """A new unknown constant.

        >>> from sympy import Function, symbols
        >>> x, y, a, b = symbols("x y a b")
        >>> X = Function("X")(x)
        >>> SolverState([X.diff(x, 2)], [X], [x]).fresh_constant()
        c1
        """
        return Symbol(self._names.fresh("c"))

    def substitute(self, unknown: Expr, solution: Expr, new: Sequence[Expr] = ()) -> None:
        """Replace the unknown (a function or a constant) by solution, an
        expression in the new unknowns new (from fresh_function,
        fresh_constant), in the equations and the infinitesimals; split the
        equations again by the coordinates their unknowns do not depend on.

        >>> from sympy import Function, symbols
        >>> x, y, a, b = symbols("x y a b")
        >>> X = Function("X")(x)
        >>> state = SolverState([X.diff(x, 2)], [X], [x])
        >>> F1 = state.fresh_function([x])
        >>> state.substitute(X, x * F1, [F1])
        >>> state.system, state.functions, state.infinitesimals
        ([x*Derivative(F1(x), (x, 2)) + 2*Derivative(F1(x), x)], [F1(x)], [x*F1(x)])
        """
        if unknown in self.functions:
            self.functions.remove(unknown)
            substitution: dict[Any, Any] = {unknown.func: Lambda(unknown.args, solution)}
        else:
            self.constants.remove(cast(Symbol, unknown))
            substitution = {unknown: solution}
        self.functions += [f for f in new if not isinstance(f, Symbol)]
        self.constants += [f for f in new if isinstance(f, Symbol)]
        self.infinitesimals = [
            expand(r.subs(substitution).doit()) if r.has(*substitution) else r
            for r in self.infinitesimals
        ]
        split: list[Expr] = []
        for e in self.system:
            e = _substitute(e, substitution) if e.has(*substitution) else e
            split += _split_free(e, self.functions, self.coordinates)
        self.system = _cleaned(split)


type Step = Callable[[SolverState], bool]


def integrate_one_term(state: SolverState) -> bool:
    """A step: integrate an equation of one term, c * d^alpha g = 0 (c free
    of the unknowns): g is a polynomial of degree < alpha_v in each variable
    v of alpha with new unknown functions of the other arguments as
    coefficients. Derivatives in one variable come before mixed ones, the
    lowest order first (g_xx = 0 before g_xxx = 0, which then vanishes).

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([X.diff(x, 2)], [X], [x])
    >>> integrate_one_term(state), state.infinitesimals, state.constants
    (True, [c1 + c2*x], [c1, c2])
    """
    candidates = []
    for e in state.system:
        found = _one_term(e, state.functions, state.constants)
        if found is not None:
            g, orders = found
            candidates.append((len(orders), sum(orders.values()), str(e), e, g, orders))
    if not candidates:
        return False
    _, _, _, e, g, orders = min(candidates, key=lambda c: c[:3])
    solution, new = _integration(g, orders, state) if orders else (S.Zero, [])
    state.log(f"  integrate: {e} = 0  ->  {g} = {solution}")
    state.substitute(g, solution, new)
    unknowns = state.functions + state.constants
    state.log(f"    {len(state.system)} equations left, unknowns {unknowns}", 2)
    return True


def solve_algebraic(state: SolverState) -> bool:
    """A step: an equation a g + b = 0 in which the unknown function g occurs
    without derivatives, a is free of the unknown functions and b contains
    only unknowns of arguments of g: g = -b/a, if that depends only on the
    arguments of g. The ODEs of the other steps
    may leave such equations (EqWorld 3.29: Y found, then X from one with
    x**n, which no ansatz has).

    >>> from sympy import Function, symbols
    >>> x, y, n, c = symbols("x y n c")
    >>> X = Function("X")(x, y)
    >>> state = SolverState([n * X * x**n + c * x], [X], [x, y])
    >>> state.constants = [c]
    >>> solve_algebraic(state), state.infinitesimals
    (True, [-c*x/(n*x**n)])
    """
    for e in state.system:
        derived = {d.expr for d in e.atoms(Derivative)}
        for g in state.functions:
            if g in derived or not e.has(g):
                continue
            a, b = e.diff(g), e.subs(g, 0)
            others = [f for f in state.functions if f != g]
            if a.has(g) or a == 0 or b.has(g) or any(a.has(f.func) for f in others):
                continue
            # other unknowns in b only of arguments of g: g stays a function
            # of its arguments (F4(x, t) = q - 1 + 2 F1_t(x, t))
            if any(b.has(f.func) and not set(f.args) <= set(g.args) for f in others):
                continue
            solution = cancel(-b / a)
            if not solution.free_symbols & set(state.coordinates) <= set(g.args):
                continue
            state.log(f"  algebraic: {e} = 0  ->  {g} = {solution}")
            state.substitute(g, solution)
            return True
    return False


def integrate_known(state: SolverState) -> bool:
    """A step: an equation c * d^k g/dv^k + b = 0 for an unknown function g
    of several variables that occurs only in this derivative, c and b free
    of the unknowns: g is the k-fold integral of -b/c by v plus a polynomial
    of degree < k in v with new unknown functions of the other arguments as
    coefficients (if SymPy integrates it; one variable is solve_linear_ode's).

    >>> from sympy import Function, symbols
    >>> u, t, c = symbols("u t c")
    >>> F = Function("F")(u, t)
    >>> state = SolverState([3 * t * F.diff(u) + 2 * c * t], [F], [u, t])
    >>> state.constants = [c]
    >>> integrate_known(state), state.infinitesimals
    (True, [-2*c*u/3 + F1(t)])
    """
    for e in state.system:
        for g in state.functions:
            derivatives = {d for d in e.atoms(Derivative) if d.expr == g}
            if len(g.args) < 2 or len(derivatives) != 1:
                continue
            d = derivatives.pop()
            if len(d.variable_count) != 1:
                continue
            v, k = d.variable_count[0]
            marker = Dummy()
            replaced = e.xreplace({d: marker})
            c, b = replaced.diff(marker), replaced.subs(marker, 0)
            if c == 0 or any(c.has(f.func) or b.has(f.func) for f in state.functions):
                continue
            rhs = cancel(-b / c)
            if not rhs.free_symbols & set(state.coordinates) <= set(g.args):
                continue
            integral: Basic = rhs
            for _ in range(k):
                integral = integrate(integral, v)
            if integral.has(Integral):
                continue
            others = [w for w in g.args if w != v]
            new = [state.fresh_function(others) for _ in range(k)]
            solution = integral + sum(f * v**i for i, f in enumerate(new))
            state.log(f"  integrate known: {e} = 0  ->  {g} = {solution}")
            state.substitute(g, solution, new)
            return True
    return False


def solve_linear_ode(state: SolverState) -> bool:
    """A step: an equation that is a linear ODE in a single unknown function
    of one variable (constants may occur), solved by a fast method of dsolve
    without integrals; its constants of integration become new unknown
    constants.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([X.diff(x) - X], [X], [x])
    >>> solve_linear_ode(state), state.infinitesimals
    (True, [c1*exp(x)])
    """
    for e in state.system:
        ode = _ode_solution(e, state.functions, state)
        if ode is not None:
            g, solution, new = ode
            state.log(f"  solve: {e} = 0  ->  {g} = {solution}  (dsolve)")
            state.substitute(g, solution, new)
            return True
    return False


def _ode_coefficients(
    e: Expr, functions: Sequence[Expr]
) -> tuple[Expr, Basic, dict[int, Expr]] | None:
    """(g, v, {k: p_k}) if e = sum_k p_k d^k g/dv^k for a single unknown g
    with derivatives in v only (other arguments of g are parameters); None
    otherwise.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> _ode_coefficients(x**2 * X.diff(x, 2) + x * X.diff(x) - X, [X])
    (X(x), x, {0: -1, 1: x, 2: x**2})
    """
    present = [f for f in functions if e.has(f.func)]
    if len(present) != 1:
        return None
    g = present[0]
    derivatives = [d for d in e.atoms(Derivative) if d.expr == g]
    variables = {v for d in derivatives for v, _ in d.variable_count}
    if len(variables) != 1 or any(a.func == g.func and a != g for a in e.atoms(AppliedUndef)):
        return None
    v = variables.pop()
    order = max(dict(d.variable_count)[v] for d in derivatives)
    terms = {k: Dummy() for k in range(order + 1)}
    replaced = expand(e).xreplace({d: terms[dict(d.variable_count)[v]] for d in derivatives})
    try:
        poly = Poly(replaced.xreplace({g: terms[0]}), *terms.values())
    except PolynomialError:
        return None
    if poly.total_degree() != 1 or poly.coeff_monomial(1) != 0:
        return None
    return g, v, {k: poly.coeff_monomial(t) for k, t in terms.items()}


def _indicial_roots(coefficients: dict[int, Expr], v: Basic) -> tuple[Expr, dict[Expr, int]] | None:
    """(L, roots) if sum_k p_k d^k g/dv^k is of Euler type, p_k = c_k
    L**(k + m) with L = alpha v + beta and the c_k free of v: the roots of
    its indicial polynomial with multiplicity, all of them; None
    otherwise.

    >>> from sympy import symbols
    >>> x = symbols("x")
    >>> _indicial_roots({2: x**2, 1: x, 0: -1}, x)
    (x, {-1: 1, 1: 1})
    """
    order = max(coefficients)
    try:
        _, factors = factor_list(coefficients[order], v)
    except PolynomialError:
        return None
    linear = [(f, m) for f, m in factors if f.has(v)]
    if len(linear) != 1 or Poly(linear[0][0], v).degree() != 1:
        return None
    base, multiplicity = linear[0]
    alpha = Poly(base, v).LC()
    r = Dummy("r")
    indicial = S.Zero
    for k, p in coefficients.items():
        c = cancel(p / base ** (k + multiplicity - order))
        if c.has(v):
            return None
        indicial += c * alpha**k * ff(r, k)
    found = roots(Poly(expand(indicial), r))
    return (base, found) if sum(found.values()) == order else None


def solve_euler_ode(state: SolverState) -> bool:
    """A step: an equation that is a linear homogeneous ODE of Euler type in
    one variable v for a single unknown g, sum_k c_k L**(k + m) d^k g/dv^k
    = 0 with L = alpha v + beta (other arguments of g are parameters):
    g = sum of L**r log(L)**j with new unknown functions of the other
    arguments as coefficients, for the roots r of the indicial polynomial
    (symbolic too, (a y + b)**(c/a)) and j below their multiplicity.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([x**2 * X.diff(x, 2) - 2 * X], [X], [x])
    >>> solve_euler_ode(state), state.infinitesimals
    (True, [c1/x + c2*x**2])
    """
    for e in state.system:
        ode = _ode_coefficients(e, state.functions)
        euler = None if ode is None else _indicial_roots(ode[2], ode[1])
        if ode is None or euler is None:
            continue
        g, v, _ = ode
        base, found = euler
        others = [a for a in g.args if a != v]
        solution: Expr = S.Zero
        new: list[Expr] = []
        for r, multiplicity in sorted(found.items(), key=lambda item: str(item[0])):
            for j in range(multiplicity):
                h = state.fresh_function(others)
                new.append(h)
                solution += h * expand(base ** expand(r)) * log(base) ** j
        state.log(f"  euler: {e} = 0  ->  {g} = {solution}")
        state.substitute(g, solution, new)
        return True
    return False


def ansatz(max_degree: int = 3, functions: Sequence[Expr] | None = None) -> Step:
    """A step that ends the solver: the remaining unknown functions as linear
    combinations of monomials in their variables (and functions of them,
    see candidate_functions) by ansatz_generators, with increasing degree up
    to max_degree until dimension many generators are found.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([X.diff(x, 2)], [X], [x], dimension=2)
    >>> ansatz(2)(state)
    True
    >>> state.generators
    [(1,), (x,)]
    """

    def step(state: SolverState) -> bool:
        def attempt(degree: int, extra: Sequence[Expr]) -> list[tuple[Expr, ...]]:
            # beyond max_degree (_search_functions) the functions' powers grow too
            return ansatz_generators(
                state.system,
                state.functions,
                state.coordinates,
                degree,
                extra,
                function_degree=2 if degree <= max_degree else degree,
                trace=state.trace,
                constants=state.constants,
                result=state.infinitesimals,
            )

        state.generators = _search(
            attempt,
            state.system,
            state.coordinates,
            state.dimension,
            max_degree if state.functions else 1,
            functions,
            state.trace,
        )
        return True

    step.__name__ = f"ansatz(max_degree={max_degree})"
    return step


def default_steps(max_degree: int = 3, functions: Sequence[Expr] | None = None) -> list[Step]:
    """integrate_one_term, solve_linear_ode, solve_euler_ode, solve_algebraic,
    integrate_known, ansatz(max_degree, functions).

    >>> [step.__name__ for step in default_steps()]  # doctest: +NORMALIZE_WHITESPACE
    ['integrate_one_term', 'solve_linear_ode', 'solve_euler_ode', 'solve_algebraic',
     'integrate_known', 'ansatz(max_degree=3)']
    """
    return [
        integrate_one_term,
        solve_linear_ode,
        solve_euler_ode,
        solve_algebraic,
        integrate_known,
        ansatz(max_degree, functions),
    ]


def run_steps(state: SolverState, steps: Sequence[Step], max_iterations: int = 1000) -> None:
    """Apply the steps: the first one that changes the state, then again from
    the first one; until a step sets the generators or none changes the
    state.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([X.diff(x, 2)], [X], [x], dimension=2)
    >>> run_steps(state, default_steps())
    >>> state.generators
    [(1,), (x,)]
    """
    for _ in range(max_iterations):
        if state.generators is not None:
            return
        if not any(step(state) for step in steps):
            return
    state.log(f"stopped after {max_iterations} steps")


def solve_determining_equations(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    system: Sequence[Expr],
    infinitesimals: Sequence[Expr],
    coordinates: Sequence[Basic],
    dimension: Any = oo,
    steps: Sequence[Step] | None = None,
    trace: bool | int = False,
    reduction_system: Sequence[Expr] | None = None,
) -> list[tuple[Expr, ...]]:
    """Generators of the solutions of the linear determining equations system
    in the unknown functions infinitesimals (of the coordinates), each a
    tuple with one component per infinitesimal.

    The steps (default: default_steps(): integrate_one_term,
    solve_linear_ode, ansatz()) are applied to a SolverState of
    reduction_system (if given, e.g. the Janet basis of system) by
    run_steps. A step is a function of the state that returns whether it
    changed it; write your own and put it into the list. If the steps end
    without generators and no equations and unknown functions are left, the
    generators are those of the remaining constants. Every generator is
    checked against system; the simplest come first.

    trace (1 or True): print every step and decision; 2: also the details of
    the steps (see ansatz_generators).

    >>> from sympy import Function, symbols, diff
    >>> x, y = symbols("x y")
    >>> X, Y = Function("X")(x, y), Function("Y")(x, y)
    >>> system = [diff(X, y), diff(Y, x), diff(X, x) + Y / y, diff(Y, y) - Y / y]
    >>> solve_determining_equations(system, [X, Y], [x, y], 2)
    [(1, 0), (-x, y)]

    A step of your own, here one that only reports, before the default ones:

    >>> def report(state):
    ...     print(len(state.system), "equations")
    ...     return False
    >>> generators = solve_determining_equations(
    ...     system, [X, Y], [x, y], 2, steps=[report, *default_steps()]
    ... )
    4 equations
    3 equations
    2 equations
    1 equations
    0 equations
    """
    state = SolverState(
        reduction_system if reduction_system is not None else system,
        infinitesimals,
        coordinates,
        dimension,
        trace,
    )
    state.log(
        f"solving {len(state.system)} determining equations for {list(infinitesimals)} "
        f"in {list(coordinates)}, dimension {dimension}"
    )
    run_steps(state, default_steps() if steps is None else steps)
    found = state.generators
    if found is None:
        found = _from_constants(state)
    result = sorted(
        (g for g in found if _satisfies(system, infinitesimals, g)),
        key=lambda g: (sum(sympify(c).count_ops() for c in g), str(g)),
    )
    for g in found:
        if g not in result:
            state.log(f"dropped, does not satisfy the determining equations: {g}")
    complete = "complete" if len(result) == dimension else "incomplete"
    state.log(f"result: {len(result)} generators of dimension {dimension}, {complete}")
    return result


def commutators(
    generators: Sequence[Sequence[Expr]],
    coordinates: Sequence[Basic],
    dimension: int,
) -> list[tuple[Expr, ...]]:
    """Commutators of the generators (and of the new ones), as long as they
    are linearly independent of the ones before and fewer than dimension:
    the algebra is closed, so an incomplete solution can miss generators
    that are commutators of the found ones (Kamke 6.134, 6.210: 7 found, the
    8th a commutator).

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> commutators([(1, 0), (x**2, x * y)], [x, y], 3)  # sl(2)
    [(2*x, y)]
    """
    known = [tuple(sympify(c) for c in g) for g in generators]
    new: list[tuple[Expr, ...]] = []
    i = 0
    while i < len(known) and len(known) < dimension:
        for j in range(i):
            a, b = known[j], known[i]
            c = tuple(
                cancel(
                    sum(
                        (
                            a[k] * diff(b[m], z) - b[k] * diff(a[m], z)
                            for k, z in enumerate(coordinates)
                        ),
                        S.Zero,
                    )
                )
                for m in range(len(coordinates))
            )
            if all(e == 0 for e in c):
                continue
            if len(linearly_independent([*known, c], coordinates)) <= len(known):
                continue
            known.append(c)
            new.append(c)
            if len(known) == dimension:
                break
        i += 1
    return new


def _from_constants(state: SolverState) -> list[tuple[Expr, ...]]:
    """Without equations and unknown functions left: one generator per
    remaining constant.

    >>> from sympy import Function, symbols
    >>> x, y, a, b = symbols("x y a b")
    >>> X = Function("X")(x)
    >>> state = SolverState([X.diff(x, 2)], [X], [x])
    >>> integrate_one_term(state)
    True
    >>> _from_constants(state)
    [(1,), (x,)]
    """
    if state.system or state.functions:
        state.log("no generators: equations or unknown functions left")
        return []
    return [
        tuple(
            expand(r.xreplace({d: int(d == c) for d in state.constants}))
            for r in state.infinitesimals
        )
        for c in state.constants
    ]


def reduce_determining_equations(
    system: Sequence[Expr],
    infinitesimals: Sequence[Expr],
    coordinates: Sequence[Basic],
    trace: bool | int = False,
) -> SolverState:
    """The state after integrate_one_term, solve_linear_ode and
    solve_euler_ode, without the ansatz: what remains to be solved.

    >>> from sympy import Function, symbols, diff
    >>> x, y = symbols("x y")
    >>> X, Y = Function("X")(x, y), Function("Y")(x, y)
    >>> r = reduce_determining_equations([diff(X, y), diff(Y, y, 2), diff(Y, y, 3)], [X, Y], [x, y])
    >>> r.infinitesimals, r.system
    ([F1(x), y*F3(x) + F2(x)], [])
    """
    state = SolverState(system, infinitesimals, coordinates, trace=trace)
    run_steps(state, [integrate_one_term, solve_linear_ode, solve_euler_ode])
    state.log(
        f"reduced: {len(state.system)} equations in {state.functions + state.constants}; "
        f"infinitesimals {state.infinitesimals}"
    )
    return state
