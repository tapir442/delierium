"""Integration of a scalar ODE by its point symmetries (#43), reduction of
order by one known generator, and integration by the symmetry class
(lie_solve; both #14).

How it works:

1. Reduction of order by one generator X (Hydon 4.1, Olver 2.5): in
   canonical coordinates (r, s) of X, X = d/ds, and an ODE of order n
   invariant under X is an ODE of order n - 1 for w = ds/dr as a function
   of r. The ODE is solved for its highest derivative, y^(n) = f; w, w',
   ..., w^(n-1) are computed with the total derivative d/dr = D_x / D_x r,
   each w^(k) linear in y^(k+1). Solving them for y', ..., y^(n-1) and
   substituting y^(n) = f gives w^(n-1) as a function of x, y, w, ...,
   w^(n-2), which depends on x and y only through r: r(x, y) = r is solved
   for y (or x), locally, with the variables positive.

2. The other symmetries: a generator Y with [X, Y] = lambda X maps the
   invariants of X to invariants of X, so it induces a symmetry of the
   reduced ODE, the prolongation of Y applied to r and w. If X spans a
   one-dimensional ideal of the algebra, all of them do; such an X is a
   common eigenvector of the ad matrices. A solvable algebra over the
   complex numbers always has one (Lie's theorem), over the reals not
   always (the Euclidean algebra e(2)): then only the normalizer of X goes
   down.

3. Integration (Olver, Theorem 2.60; Bluman-Anco 3.4.3): reduce as long as
   there are symmetries. A first order ODE w' = g(r, w) with a symmetry
   (xi, eta) is a quadrature in its canonical coordinates, unless eta = xi g:
   then the solutions are the orbits, an invariant equals a constant. A
   first order ODE without symmetries is left to dsolve's fast methods; an
   ODE of higher order without symmetries ends the integration
   (NotImplementedError). Going back up, a solution of the reduced ODE is
   solved for w = ds/dr, and s(x, y) = int w dr + C is a solution of the ODE
   one order higher: n symmetries of a solvable algebra give the general
   solution of an ODE of order n by n quadratures. Where a solution is not
   solved for w (an integral of an arbitrary function, y'' = f(y')), w or
   the upper limit of the integral becomes the parameter p of a curve
   r(p), w(p), and s = int w r'(p) dp: a ParametricSolution x(p), y(p).

4. Second and third order ODEs by the symmetry class (lie_solve, #14;
   Schwarz, chapter 7, LieSolve), where the generators do not integrate the
   ODE: a group that is not solvable (S^2_8: sl(3), S^2_{3,1}, S^2_{3,2}:
   sl(2), S^3_6), or generators that are not all known. canonical_form (#13)
   gives the class, u = sigma(x, y), v = rho(x, y) and the canonical form
   in v(u); it is solved by integrate_ode with its own symmetries (the
   canonical generators of the class) or else by dsolve, and the solutions
   are taken back by u -> sigma, v -> rho. Only for the classes whose group
   has at least the dimension of the order: S^2_{2,*}, S^2_{3,*}, S^2_8,
   S^3_{3,*}, S^3_{4,*}, S^3_{5,*}, S^3_6, S^3_7.

Which generator to reduce by first: one spanning an ideal, then one with
the largest normalizer; among those one with xi = 0 (x stays the independent
variable), then the simplest. If an integration fails, the next choice is
tried.
"""

import re
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, replace
from itertools import chain as concatenated
from itertools import count
from typing import Any, Literal, overload

from sympy import (
    Add,
    Basic,
    Derivative,
    Dummy,
    Eq,
    Expr,
    Function,
    Integral,
    Pow,
    S,
    Symbol,
    Tuple,
    cancel,
    dsolve,
    exp,
    expand,
    fraction,
    log,
    ode_order,
    simplify,
    solve,
    sqrt,
    symbols,
    together,
)
from sympy.core.function import AppliedUndef
from sympy.functions.elementary.trigonometric import (
    InverseTrigonometricFunction,
)
from sympy.polys.polyerrors import BasePolynomialError

from delierium.by_derivative import derivative_solution
from delierium.by_linear import (
    linear_in_power,
    schwarzian_form,
    schwarzian_left,
    schwarzian_solution,
)
from delierium.canonical_forms import canonical_form
from delierium.constant_arguments import constant_solution
from delierium.contact_curves import contact_solution
from delierium.emden_fowler import (
    emden_fowler_back,
    emden_fowler_curves,
    emden_fowler_image,
    emden_fowler_parameters,
    emden_fowler_path,
    modified_emden_fowler,
)
from delierium.first_integrals import named_integrals
from delierium.five_thirds import five_thirds_curves
from delierium.function_arguments import argument_solution
from delierium.generator_reduction import _choices, _independent, _Level, _reduce
from delierium.helpers import (
    matching_hints,
    plain_symbol,
)
from delierium.invariants import FAST_HINTS, canonical_coordinates
from delierium.lambda_symmetries import Jet, first_integral_of, lambda_reduction, linear_in
from delierium.legendre import legendre_curves
from delierium.lie_algebra import VectorField
from delierium.linear_factor import linear_factor, linear_factor_curves
from delierium.lower_equations import (
    _by_operators,
    _in_symbols,
    _integral_chain,
    _lowered,
    _reductions,
)
from delierium.named_functions import Known, with_arbitrary, with_known
from delierium.ode_basics import _equation, _fresh, _jets, _linear_form, _solve, _solved
from delierium.ode_classes import (
    Curve,
    abel_first_coefficients,
    abel_first_particular,
    abel_first_solution,
    abel_first_to_second,
    abel_second_coefficients,
    abel_second_curves,
    abel_second_solution,
    curve_is_real,
    curve_satisfies,
    exact_solution,
    first_integral,
    invariant_lines,
    linear_solution,
    riccati_coefficients,
    riccati_solution,
)
from delierium.one_term import one_term, one_term_curves
from delierium.order_reductions import solution_back
from delierium.partial_solutions import PartialSolution, integrated, partial_solution
from delierium.quadratic_integrals import quadratic_solution, x_of_y
from delierium.quadratures import _last_quadrature, _quadrature
from delierium.reduced_curves import reduced_solution
from delierium.remaining_equations import reduced_once
from delierium.slope_variable import slope_variable_curves
from delierium.two_terms import two_term_curves, two_term_path, two_terms

__all__ = [
    "OrderReduction",
    "ParametricSolution",
    "PartialSolution",
    "back_transform",
    "integrate_ode",
    "lie_solve",
    "reduce_order",
]

type Generator = VectorField | Sequence[Any]


@dataclass(frozen=True, repr=False)
class ParametricSolution:
    """A family of solution curves x = x(p), y = y(p) with the parameter p
    (#43): where a first integral is not solved for the derivative, the
    derivative is the parameter (Kamke, y'' = f(y'): x = C1 + int dp/f(p),
    y = C2 + int p dp/f(p)). x and y are expressions for the independent
    and the dependent variable.

    With a relation (#276) x and y depend on two parameters, p and second,
    and the relation, which holds the constant, connects these: the curve
    where int ds/g(s) - int f(p) dp = C1 is not solved for s.

    >>> from sympy import symbols
    >>> p, q, c = symbols("p q C1")
    >>> ParametricSolution(p, p, p**2)
    ParametricSolution(parameter=p, x=p, y=p**2)
    >>> ParametricSolution(p, p + q, p * q, q, Eq(p - q, c))
    ParametricSolution(parameter=p, x=p + q, y=p*q, second=q, relation=Eq(p - q, C1))
    """

    parameter: Symbol
    x: Expr
    y: Expr
    second: Symbol | None = None
    relation: Eq | None = None

    def __repr__(self) -> str:
        shown = f"parameter={self.parameter!r}, x={self.x!r}, y={self.y!r}"
        if self.relation is not None:
            shown += f", second={self.second!r}, relation={self.relation!r}"
        return f"ParametricSolution({shown})"

    @property
    def free_symbols(self) -> set[Basic]:
        """The symbols of x, y and the relation, the parameters among them.

        >>> from sympy import symbols
        >>> p, c = symbols("p C1")
        >>> sorted(ParametricSolution(p, p, c * p).free_symbols, key=str)
        [C1, p]
        """
        found = S(self.x).free_symbols | S(self.y).free_symbols
        return found if self.relation is None else found | self.relation.free_symbols


type Solution = Eq | ParametricSolution

# reductions tried per integration, choices that fail included
_BUDGET = 12
# seconds for the Janet basis of the symmetries of a reduced ODE whose
# inherited symmetries are used up (Hydon 6.2, #43)
_ANEW_TIMEOUT = 10.0


class _Integration:
    """The integration of one ODE: constants C1, C2, ... and the budget of
    reductions."""

    def __init__(self, anew: bool = False) -> None:
        """Fresh constants and the full budget; anew: reduced ODEs without
        inherited symmetries are integrated on their own (_anew).

        >>> _Integration().constant()
        C1
        """
        self.constants = count(1)
        self.used: set[Symbol] = set()
        self.budget = _BUDGET
        self.anew = anew

    def constant(self) -> Symbol:
        """The next constant.

        >>> integration = _Integration()
        >>> integration.constant(), integration.constant()
        (C1, C2)
        """
        c = Symbol(f"C{next(self.constants)}")
        self.used.add(c)
        return c

    def solve(self, level: _Level) -> list[Solution]:
        """The general solution of the level, relations between t and w_0
        (or curves t(p), w_0(p)) with order constants.

        >>> from sympy import S, symbols
        >>> x, w0, w1, w2 = symbols("x w0 w1 w2")
        >>> _Integration().solve(_Level(x, [w0, w1, w2], S(0), [(1, 0), (0, 1)]))  # w'' = 0
        [Eq(w0, C1*x + C2)]
        """
        if not level.generators:
            return self._without_symmetries(level)
        error: Exception = NotImplementedError("no reduction left")
        for generator, others in _choices(level.generators, level.t, level.w[0]):
            if self.budget <= 0:
                break
            self.budget -= 1
            try:
                return self._by(level, generator, others)
            except NotImplementedError as e:
                error = e
        raise error

    def _by(self, level: _Level, generator: tuple[Expr, Expr], others: list) -> list[Solution]:
        """The general solution, by reduction by the generator.

        w' = w with the scaling w d/dw:

        >>> from sympy import symbols
        >>> x, w0, w1 = symbols("x w0 w1")
        >>> _Integration()._by(_Level(x, [w0, w1], w0, [(0, w0)]), (0, w0), [])
        [Eq(log(w0), C1 + x)]
        """
        t, w = level.t, level.w
        if level.order == 1 and simplify(S(generator[1]) - S(generator[0]) * level.rhs) == 0:
            # the solutions are the orbits
            (r,), _ = canonical_coordinates(generator, [t, w[0]])
            return [Eq(r, self.constant())]
        reduced, r, s = _reduce(level, generator, others)
        v = reduced.w[0]
        relations = [Eq(v, reduced.rhs)] if level.order == 1 else self.solve(reduced)
        result: list[Solution] = []
        for relation in relations:
            if isinstance(relation, ParametricSolution):
                curves = [relation]
            elif branches := _branches(relation, v):
                for branch in branches:
                    branch = _absorbed(branch, sorted(branch.free_symbols & self.used, key=str))
                    quadrature = _quadrature(branch, reduced.t, r)
                    # a branch with w = 0 or infinite
                    if not quadrature.has(S.ComplexInfinity, S.NaN):
                        result.append(Eq(s, quadrature + self.constant()))
                continue
            elif not (curves := _parametrized(relation, reduced.t, v)):
                raise NotImplementedError(f"{relation} not solved for the derivative")
            for curve in curves:
                result.extend(self._lifted(curve, level, r, s))
        return result

    def _lifted(
        self, curve: ParametricSolution, level: _Level, r: Expr, s: Expr
    ) -> list[ParametricSolution]:
        """A curve r(p), w(p) of the reduced level as curves t(p), w_0(p) of
        the level: s = int w dr = int w r'(p) dp + C, and r(t, w_0) = r(p),
        s(t, w_0) = s(p) solved for t and w_0.

        y'' = 0 by d/dy (r = x, s = y) and the curve x = p, y' = 1:

        >>> from sympy import symbols
        >>> x, w0, w1, w2, p = symbols("x w0 w1 w2 p")
        >>> level = _Level(x, [w0, w1, w2], S(0), [])
        >>> _Integration()._lifted(ParametricSolution(p, p, S(1)), level, x, w0)
        [ParametricSolution(parameter=p, x=p, y=C1 + p)]
        """
        p, t, w0 = curve.parameter, level.t, level.w[0]
        quadrature = _quadrature(cancel(curve.y * curve.x.diff(p)), p, p) + self.constant()
        return _through(ParametricSolution(p, curve.x, quadrature), r, s, t, w0)

    def _without_symmetries(self, level: _Level) -> list[Solution]:
        """A first order ODE by dsolve's fast methods; a reduced ODE (of any
        order) then anew (_anew).

        >>> from sympy import symbols
        >>> x, w0, w1 = symbols("x w0 w1")
        >>> _Integration()._without_symmetries(_Level(x, [w0, w1], x * w0, []))
        [Eq(w0, C1*exp(x**2/2))]
        """
        if level.order > 1:
            if level.reduced and self.anew:
                return self._anew(level)
            raise NotImplementedError(
                f"no symmetries left for an ODE of order {level.order}: {level.rhs}"
            )
        t, w0 = level.t, level.w[0]
        # a fresh name: the ODE may hold an arbitrary function f
        name = _fresh(level.rhs, ["f"])[0]
        f = Function(name)(t)  # pylint: disable=not-callable
        ode = Eq(f.diff(t), level.rhs.subs(w0, f))
        for hint in matching_hints(ode, f, FAST_HINTS):
            try:
                solution = dsolve(ode, f, hint=hint)
            # TypeError: SymPy compares symbolic interval ends (2.6.2.20);
            # RecursionError in its solve (3.5.3.45)
            except (NotImplementedError, ValueError, TypeError, RecursionError):
                continue
            solutions = solution if isinstance(solution, list) else [solution]
            # 1st_exact may "solve" for f with f still on the right (#217)
            if any(e.lhs == f and e.rhs.has(f) for e in solutions):
                continue
            c = self.constant()
            return [
                Eq(e.lhs.subs(f, w0), e.rhs.subs(f, w0)).subs(Symbol("C1"), c) for e in solutions
            ]
        if level.reduced and self.anew:
            return self._anew(level)
        raise NotImplementedError(f"first order ODE without symmetries not solved: {ode}")

    def _anew(self, level: _Level) -> list[Solution]:
        """A reduced ODE without inherited symmetries, on its own (Hydon 6.2:
        it may have symmetries the ODE does not induce, or belong to a class):
        of first order by integrate_ode's first-order strategies (Riccati,
        Abel, integrating factors, inherited symmetries), of higher order by
        integrate_ode, the Janet basis of its symmetries limited to
        _ANEW_TIMEOUT seconds. Its constants are renamed to the next ones of
        this integration.

        w'' = w' / t, left without symmetries:

        >>> from sympy import symbols
        >>> t, w0, w1, w2 = symbols("t w0 w1 w2")
        >>> integration = _Integration(anew=True)
        >>> integration.constant()
        C1
        >>> integration._anew(_Level(t, [w0, w1, w2], w1 / t, [], reduced=True))
        [Eq(w0, C2 + C3*t**2/2)]
        """
        t, w, n = level.t, level.w, level.order
        f = Function(_fresh(level.rhs, ["f"])[0])(t)  # pylint: disable=not-callable
        ode = f.diff(t, n) - level.rhs.xreplace({w[k]: f.diff(t, k) for k in range(n)})
        # pylint: disable-next=import-outside-toplevel  # janet_basis imports symmetries
        from delierium.janet_basis import LimitExceededError

        try:
            solutions = (
                _first_order_by_translation(ode, f, t)
                or _first_order_by_class(ode, f, t)
                or _first_order_by_inherited(ode, f, t)
                if n == 1
                else integrate_ode(ode, f, t, timeout=_ANEW_TIMEOUT)
            )
        except (NotImplementedError, LimitExceededError) as e:
            raise NotImplementedError(
                f"no symmetries left for an ODE of order {n}: {level.rhs}"
            ) from e
        if not solutions:
            raise NotImplementedError(f"first order ODE without symmetries not solved: {ode}")
        old = sorted(_constants(solutions), key=lambda c: int(c.name[1:]))
        new = {c: self.constant() for c in old}
        result: list[Solution] = []
        for s in solutions:
            if isinstance(s, ParametricSolution):
                x, y = S(s.x).xreplace(new), S(s.y).xreplace(new)
                result.append(replace(s, x=x, y=y))
            else:
                result.append(Eq(s.lhs.subs(f, w[0]), s.rhs.subs(f, w[0])).xreplace(new))
        return result


def _branches(relation: Eq, v: Symbol) -> list[Expr]:
    """relation solved for v, [] if solve fails, or without trying where v
    is inside an inverse trigonometric function and a log or exp (a first
    integral of an Abel equation, PZ 3.4.1.4: solve searches for Lambert W
    solutions without end).

    >>> from sympy import atan, log, symbols
    >>> r, v = symbols("r v")
    >>> _branches(Eq(v**2, r), v), _branches(Eq(r, v + log(v) + v**v), v)
    ([-sqrt(r), sqrt(r)], [])
    >>> _branches(Eq(r, log(v + 1) + atan(v)), v)
    []
    """
    if relation.lhs == v and not relation.rhs.has(v):
        return [relation.rhs]
    kinds = {
        type(f) for f in relation.atoms(Function) if f.has(v) and not isinstance(f, AppliedUndef)
    }
    if any(issubclass(k, InverseTrigonometricFunction) for k in kinds) and kinds & {log, exp}:
        return []
    try:
        # v left inside an integral (its limit) is no solution for v
        return [s for s in _solve(relation, v) if not s.has(v)]
    except NotImplementedError:
        return []


def _parametrized(relation: Eq, r: Symbol, v: Symbol) -> list[ParametricSolution]:
    """The curves r(p), v(p) of a relation not solved for v: the parameter
    p is v, or the upper limit phi(r, v) of an integral in it (phi = p
    solved for v); the relation in r and p is solved for r. [] if that
    fails.

    >>> from sympy import log, symbols
    >>> r, v = symbols("r v")
    >>> _parametrized(Eq(r, v + log(v)), r, v)
    [ParametricSolution(parameter=_p, x=_p + log(_p), y=_p)]
    """
    e = relation.lhs - relation.rhs
    p = Dummy("p")
    limits = {b for i in e.atoms(Integral) for _, *bounds in i.limits for b in bounds}
    for phi in [v, *sorted((b for b in limits if b.has(v) and b != v), key=str)]:
        try:
            pairs = (
                [(e.xreplace({v: p}), p)]
                if phi == v
                else [(e.xreplace({phi: p}).subs(v, V), V) for V in _solve(phi - p, v)]
            )
        except NotImplementedError:
            continue
        curves = []
        for f, V in pairs:
            if f.has(v):
                continue
            try:
                ts = _solve(f, r)
            except NotImplementedError:
                continue
            curves += [ParametricSolution(p, T, V.subs(r, T)) for T in ts if not T.has(r)]
        if curves:
            return curves
    return []


def _absorbed[B: Basic](e: B, constants: Sequence[Symbol]) -> B:
    """e with exp(k C + a) written C**k exp(a) for each constant C that
    occurs only in such exponentials (C for exp(C), another constant).

    >>> from sympy import exp, symbols
    >>> x, c1, c2 = symbols("x C1 C2")
    >>> _absorbed(exp(2 * c1 + x) + c2 * exp(c2), [c1, c2])
    C1**2*exp(x) + C2*exp(C2)
    """
    for c in constants:
        powers = [a for a in e.atoms(exp) if a.has(c)]
        if not powers or e.xreplace({a: Dummy() for a in powers}).has(c):
            continue
        replacement = {}
        for a in powers:
            k = a.args[0].diff(c)
            if not k.is_Rational or a.args[0].diff(c, 2) != 0:
                break
            replacement[a] = c**k * exp(cancel(a.args[0] - k * c))
        else:
            e = e.xreplace(replacement)
    return e


def _generators(generators: Sequence[Generator], y: Expr, w0: Symbol) -> list[tuple[Expr, Expr]]:
    """The generators as tuples (xi, eta), the plain symbol of y replaced by
    w0.

    >>> from sympy import Function, symbols
    >>> x, w0 = symbols("x w0")
    >>> y = Function("y")(x)
    >>> _generators([(x, symbols("y"))], y, w0)
    [(x, w0)]
    """
    name = plain_symbol(y)
    result = []
    for g in generators:
        components = g.coefficients if isinstance(g, VectorField) else g
        result.append(tuple(S(c).subs(name, w0) for c in components))
    return result


@dataclass
class OrderReduction:
    """An ODE reduced by one generator X: equation is the ODE of order n - 1
    for function = w(r), solved for its highest derivative; r and s are the
    canonical coordinates of X in the independent and dependent variable
    (X s = 1, w = ds/dr); generators are the symmetries of the reduced ODE
    induced by the other generators given, in the plain symbols of r and
    w."""

    equation: Eq
    function: Expr
    r: Expr
    s: Expr
    generators: list[tuple[Expr, Expr]]


def reduce_order(
    ode: Expr | Eq,
    generator: Generator,
    dependent: Expr,
    independent: Symbol,
    others: Sequence[Generator] = (),
) -> OrderReduction:
    """The ODE (= 0, or an Eq) reduced by a symmetry: an ODE of one order
    less for w = ds/dr in the canonical coordinates (r, s) of the generator.
    Generators among the others whose commutator with it is a multiple of
    it induce symmetries of the reduced ODE.

    y'' = y'**2/y + y'/x (Hydon, Example 4.4 without the parameter) by the
    scaling y d/dy: r = x, w = y'/y, and the scaling of x remains:

    >>> from sympy import Function, symbols
    >>> x, y_ = symbols("x y")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - y.diff(x) ** 2 / y - y.diff(x) / x
    >>> red = reduce_order(ode, (0, y_), y, x, [(x, 0)])
    >>> red.equation, red.r, red.s, red.generators
    (Eq(Derivative(w(r), r), w(r)/r), x, log(y), [(r, -w)])
    """
    expression, w, branches = _solved(ode, dependent, independent)
    (X, *rest) = _generators([generator, *others], dependent, w[0])
    normalizing = [g for g in rest if _normalizes(g, X, independent, w[0])]
    reduced, r, s = _reduce(_Level(independent, w, branches[0], []), X, normalizing)
    r_name, w_name = (Symbol(name) for name in _fresh(expression, ["r", "w"]))
    fun = Function(str(w_name))(r_name)  # pylint: disable=not-callable
    to_function = {v: fun.diff(r_name, k) for k, v in enumerate(reduced.w)}
    to_function[reduced.t] = r_name
    plain = {w[0]: plain_symbol(dependent)}
    induced = {reduced.t: r_name, reduced.w[0]: w_name}
    return OrderReduction(
        Eq(fun.diff(r_name, len(w) - 2), reduced.rhs.xreplace(to_function)),
        fun,
        r.xreplace(plain),
        s.xreplace(plain),
        [(a.xreplace(induced), b.xreplace(induced)) for a, b in reduced.generators],
    )


def _normalizes(g: tuple[Expr, Expr], X: tuple[Expr, Expr], t: Symbol, w0: Symbol) -> bool:
    """Whether [X, g] is a constant multiple of X.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> _normalizes((x, y), (1, 0), x, y), _normalizes((x**2, 0), (1, 0), x, y)
    (True, False)
    """
    bracket = VectorField(list(X), [t, w0]).commutator(VectorField(list(g), [t, w0]))
    ratios = {simplify(b / S(a)) for a, b in zip(X, bracket.coefficients, strict=True) if S(a) != 0}
    zero_outside = all(
        simplify(b) == 0 for a, b in zip(X, bracket.coefficients, strict=True) if S(a) == 0
    )
    return zero_outside and len(ratios) == 1 and not ratios.pop().has(t, w0)


@overload
def integrate_ode(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    *,
    timeout: float | None = None,
    partial: Literal[False] = False,
) -> list[Solution]: ...


@overload
def integrate_ode(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    *,
    timeout: float | None = None,
    partial: bool,
) -> list[Solution] | list[PartialSolution]: ...


def integrate_ode(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    *,
    timeout: float | None = None,
    partial: bool = False,
) -> list[Solution] | list[PartialSolution]:
    """The general solution of a scalar ODE (= 0, or an Eq) by its point
    symmetries, as equations between the independent variable and the
    dependent function with constants C1, C2, ... (implicit where solving for
    the function fails, ParametricSolution where a first integral is not
    solved for the derivative). Generators are tuples in the plain symbols of the
    variables, or VectorFields; by default those of lie_symmetries.
    NotImplementedError for a derivative of symbolic order, or if the
    symmetries do not suffice (an ODE of order two or more without symmetries
    remains) or a step fails, and for an ODE of order two or three the
    canonical form of its symmetry class does not help either (lie_solve, #14:
    for groups that are not solvable, or generators not all given).
    timeout limits the Janet basis of the symmetries, in seconds (LimitExceededError).

    y'' = y'**2/y by the translation d/dx and the scaling y d/dy:

    >>> from sympy import Function, exp, symbols
    >>> x, y_ = symbols("x y")
    >>> y = Function("y")(x)
    >>> integrate_ode(y.diff(x, 2) - y.diff(x) ** 2 / y, y, x, [(1, 0), (0, y_)])
    [Eq(y(x), C2*exp(C1*x))]

    A first-order ODE without given generators is tried first with the
    symmetries inherited from its derivative (#158), one with y' in an
    arbitrary function by contact_curves (#276; one branch of the roots, no
    singular solutions):

    >>> f = Function("f")
    >>> integrate_ode(y - x * y.diff(x) - f(y.diff(x)), y, x)
    [Eq(y(x), C1*x + f(C1))]

    >>> integrate_ode(y.diff(x) - y / x - x * exp(y / x), y, x)
    [Eq(y(x), x*log(-1/(-C1 + x)))]

    partial=True (#276), for a linear ODE whose general solution is not found
    or takes too long: a PartialSolution with the solutions known and the
    equation of order two or more that remains, without the search for the
    general solution, or without known solutions the equation integrated once
    by an integrating factor; that search as usual if neither is found or only
    an equation of first order would remain. Not with generators (ValueError).
    For a second-order ODE with arbitrary functions that is not linear and
    not solved: the first-order equation that remains (_remaining); for one
    quadratic in y' with a lambda-symmetry such an equation, or a linear one
    of second order (_lambda_reduced, #155). For a
    nonlinear ODE of order three or more that is not solved without symmetries:
    the equation of one order less that remains (_lowered), or the equation in
    y with constants C1, ... that first integrals leave (_integral_chain) if
    these lower the order by more or there is no other.

    >>> f = Function("f")(x)
    >>> (found,) = integrate_ode(y.diff(x, 3) + f * (x * y.diff(x) - y), y, x, partial=True)
    >>> found.solutions
    (x,)
    >>> f, g = Function("f"), Function("g")
    >>> (found,) = integrate_ode(y.diff(x, 2) - f(y) * g(y.diff(x)), y, x, partial=True)
    >>> print(found.equation, found.variable)
    Eq(Derivative(u(s), s), f(s)*g(u(s))/u(s)) Eq(s, y(x))
    """
    if not all(S(d.derivative_count).is_Integer for d in _equation(ode).atoms(Derivative)):
        raise NotImplementedError("a derivative of symbolic order")
    if partial and (known := _partial(ode, dependent, independent, generators)):
        return known
    if partial and (linear := _by_derivative(ode, dependent, independent, True)):
        return (
            _transformed(ode, dependent, independent)
            or _by_lower_order(ode, dependent, independent)
            or linear
        )
    if partial and _with_arbitrary_functions(ode, dependent, independent):
        return (
            _transformed(ode, dependent, independent)
            or _remaining(ode, dependent, independent)
            or _lambda_reduced(ode, dependent, independent)
            or _by_symmetries(ode, dependent, independent, None, timeout)
        )
    if partial and (reduced := _lambda_reduced(ode, dependent, independent)):
        return _transformed(ode, dependent, independent) or reduced
    if partial and ode_order(_equation(ode), dependent) > 2:
        chain = _integral_chain(ode, dependent, independent)
        left = [PartialSolution((), e, None) for e in chain[-1:]]
        # one order less in new variables, more by two or more first integrals
        lowered = left if len(chain) > 1 else _lowered(ode, dependent, independent) or left
        if lowered := lowered or _by_schwarzian(ode, dependent, independent, True):
            return (
                _transformed(ode, dependent, independent, search=False)
                or _by_lower_order(ode, dependent, independent)
                or _by_linear_operator(ode, dependent, independent)
                or _by_integrating_factors(ode, dependent, independent, chain)
                or lowered
            )
    return _general_solution(ode, dependent, independent, generators, timeout)


def _general_solution(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    timeout: float | None = None,
) -> list[Solution]:
    """integrate_ode without partial results."""
    if generators is None and (
        first_order := _first_order_not_solved(ode, dependent, independent)
        or _first_order_by_translation(ode, dependent, independent)
        or _first_order_by_class(ode, dependent, independent)
        or _first_order_by_inherited(ode, dependent, independent)
    ):
        return first_order
    if generators is not None:
        return _by_symmetries(ode, dependent, independent, generators, timeout)
    if solved := (
        _transformed(ode, dependent, independent)
        or _by_lower_order(ode, dependent, independent)
        or _by_linear_operator(ode, dependent, independent)
        or _by_integrating_factors(ode, dependent, independent)
    ):
        return solved
    return _by_symmetries_or_later(ode, dependent, independent, timeout)


def _by_symmetries_or_later(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, timeout: float | None
) -> list[Solution]:
    """The symmetries, and what is tried after them: _by_named_functions (with powers
    that are not rational already in _by_integrals) and the energy of an autonomous
    ODE (_by_quadratic_integral).

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_symmetries_or_later(y.diff(x, 2) - y.diff(x) ** 2 / y, y, x, None)
    [Eq(y(x), exp(C1*x + C2))]
    """
    named_before = not _rational_powers(ode, dependent, independent)
    try:
        solutions = _by_symmetries(ode, dependent, independent, None, timeout)
    except NotImplementedError:
        if not named_before and (named := _by_named_functions(ode, dependent, independent)):
            return named
        if found := _by_quadratic_integral(ode, dependent, independent, energy=True):
            return found
        raise
    if solutions or named_before:
        return solutions
    return _by_named_functions(ode, dependent, independent)


def _curves_of_lower(equation: Expr, y: Expr, x: Symbol) -> list[tuple[Symbol, Expr, Expr]]:
    """The curves (_curves) of the solutions of an equation of _by_lower_order;
    [] if it is not solved. An implicit solution may give no curve: then the
    next method.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> ode = y * y.diff(x, 2) + y.diff(x) ** 2 - x
    >>> [Y.subs(p, x) for p, _, Y in _curves_of_lower(ode, y, x)]
    [sqrt(C1 + C2*x + x**3/3), -sqrt(C1 + C2*x + x**3/3)]
    """
    try:
        for method in (_transformed, _by_named_functions, _by_lower_order):
            if curves := [c for s in method(equation, y, x) for c in _curves(s, y, x)]:
                return curves
    except (NotImplementedError, BasePolynomialError):
        pass
    return []


def _by_lower_order(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 3 that is not linear, reduced by one order
    (order_reductions), where the reduced ODE is solved without a search for
    symmetries, and one quadrature (PZ 3.2-3.5); [] otherwise.

    >>> from sympy import Function, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> _by_lower_order(y.diff(x, 3) - y.diff(x, 2) ** 2 / y.diff(x), y, x)
    [ParametricSolution(parameter=p, x=C1 + C2*log(p), y=C2*p + C3)]
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 3 or _linear_form(ode, dependent, independent) is not None:
        return []
    found, back = _reductions(ode, dependent, independent)
    x = next(v for v, value in back.items() if value == independent)
    constant = Symbol(_fresh(equation, [f"C{n}"])[0])
    for reduction in found:
        new, v = reduction.new, reduction.new.args[0]
        curves = _curves_of_lower(reduction.equation, new, v)
        if not curves:
            continue
        result: list[Solution] = []
        for curve in curves:
            p, at_x, at_y = solution_back(reduction, curve, x, constant, _last_quadrature)
            if at_x == p:
                result.append(Eq(dependent, at_y.subs(p, independent)))
            elif reduction.kind == "autonomous" and curve[1] == p:
                result.append(Eq(independent, at_x.subs(p, reduction.variable.subs(back))))
            else:
                name = Symbol(_fresh(Tuple(equation, at_x, at_y), ["p"])[0])
                result.append(ParametricSolution(name, at_x.subs(p, name), at_y.subs(p, name)))
        return result
    return []


def _by_linear_operator(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 3 for u = G(D) y (_by_operators) solved for u(x)
    without a search for symmetries, then the linear ODE G(D) y = u(x); []
    otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> u = y.diff(x, 2) - y
    >>> _by_linear_operator(u.diff(x) - u**2, y, x)[0].lhs
    y(x)
    """
    known = _equation(ode).free_symbols
    for equation, new, G in _by_operators(ode, dependent, independent):
        m = ode_order(equation.lhs, new)
        try:
            lower = _directly_solved(equation, new, independent)
            solutions: list[Solution] = []
            names = _fresh(_equation(ode), [f"K{k}" for k in range(1, m + 1)])
            back = {Symbol(name): Symbol(f"C{k}") for k, name in enumerate(names, start=1)}
            for s in lower:
                if not isinstance(s, Eq) or s.lhs != new or s.rhs.has(new):
                    # not all branches
                    solutions = []
                    break
                own = sorted(_constants([s]) - known, key=lambda c: int(c.name[1:]))
                u = s.rhs.xreplace(dict(zip(own, back, strict=False)))
                found = _linear(G - u, dependent, independent)
                mine = {c: Symbol(f"C{int(c.name[1:]) + m}") for c in _constants(found) - known}
                solutions += _renamed(found, mine | back)
        except (NotImplementedError, BasePolynomialError):
            continue
        if solutions:
            return solutions
    return []


def _curves(solution: Solution, y: Expr, x: Symbol) -> list[tuple[Symbol, Expr, Expr]]:
    """_curve, with both roots of a solution y**2 = R(x); the parameter is
    positive.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> [Y.subs(p, x) for p, _, Y in _curves(Eq(y**2, x + 1), y, x)]
    [sqrt(x + 1), -sqrt(x + 1)]
    """
    if isinstance(solution, Eq) and solution.lhs == y**2 and not solution.rhs.has(y):
        solutions: list[Solution] = [Eq(y, sign * sqrt(solution.rhs)) for sign in (1, -1)]
    else:
        solutions = [solution]
    found = []
    for s in solutions:
        if (curve := _curve(s, y, x)) is not None:
            p = Dummy("p", positive=True)
            found.append((p, curve[1].subs(curve[0], p), curve[2].subs(curve[0], p)))
    return found


def _by_integrating_factors(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, chain: Sequence[Eq] | None = None
) -> list[Solution]:
    """An ODE of order >= 3 with first integrals (chain = _integral_chain), the
    equation of lowest order that remains solved without a search for
    symmetries, else the one before; [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> first, second, third = (y.diff(x, k) for k in (1, 2, 3))
    >>> _by_integrating_factors(y * third - first * second - y * second, y, x)[0].lhs
    y(x)
    """
    if chain is None:
        chain = _integral_chain(ode, dependent, independent)
    known = _equation(ode).free_symbols
    # the methods for the lower equation have a C1 of their own
    names = _fresh(_equation(ode), [f"K{k}" for k in range(1, len(chain) + 1)])
    neutral = {e.rhs: Symbol(name) for e, name in zip(chain, names, strict=True)}
    for k in range(len(chain), 0, -1):
        lower, integrals = named_integrals(chain[k - 1].xreplace(neutral), dependent, independent)
        try:
            solutions = _directly_solved(lower, dependent, independent)
        except (NotImplementedError, BasePolynomialError):
            continue
        if solutions:
            own = sorted(_constants(solutions) - known, key=lambda c: int(c.name[1:]))
            new = {c: Symbol(f"C{int(c.name[1:]) + k}") for c in own}
            found = _with_integrals(solutions, integrals)
            # last: the integrals hold constants of the chain, too
            return _renamed(found, new | {name: c for c, name in neutral.items()})
    return []


def _renamed(solutions: Sequence[Solution], names: dict[Symbol, Symbol]) -> list[Solution]:
    """The solutions with other names of their constants.

    >>> from sympy import symbols
    >>> x, C1, C2, K = symbols("x C1 C2 K")
    >>> _renamed([Eq(x, C1 + K)], {C1: C2, K: C1})
    [Eq(x, C1 + C2)]
    """
    return [
        replace(s, x=S(s.x).xreplace(names), y=S(s.y).xreplace(names))
        if isinstance(s, ParametricSolution)
        else s.xreplace(names)
        for s in solutions
    ]


def _directly_solved(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """The solutions by the methods that need no symmetries, [] if none solves it.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _directly_solved(y.diff(x) - y / x, y, x)
    [Eq(-y(x)/x, C1)]
    """
    if ode_order(_equation(ode), dependent) == 1:
        by_translation = _first_order_by_translation(ode, dependent, independent)
        return by_translation or _first_order_by_class(ode, dependent, independent)
    return (
        _transformed(ode, dependent, independent, search=False)
        or _by_named_functions(ode, dependent, independent)
        or _by_lower_order(ode, dependent, independent)
    )


def _rational_powers(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> bool:
    """The ODE consists of powers with rational exponents, those of the
    derivatives integers: no functions like sinh y, no y**n.

    >>> from sympy import Function, exp, sqrt, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> [
    ...     _rational_powers(y.diff(x, 2) - e, y, x)
    ...     for e in (x * sqrt(y), y**n, exp(y), sqrt(y.diff(x)))
    ... ]
    [True, False, False, False]
    """
    equation = _equation(ode)
    w, jets = _jets(equation, dependent, independent)
    names = {independent, *w}
    return not any(
        f.exp.free_symbols or (f.base in w[1:] and not f.exp.is_integer)
        if isinstance(f, Pow)
        else f.free_symbols & names
        for f in jets.atoms(Pow, Function)
        if f.free_symbols & names
    )


def _transformed(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, search: bool = True
) -> list[Solution]:
    """An ODE of order >= 2 by the methods that need no symmetries, [] if none
    of them solves it. search: symmetries for the first integral of an exact ODE.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _transformed(y.diff(x, 2) - y.diff(x), y, x)
    [Eq(y(x), C1 + C2*exp(x))]
    """
    return (
        _constant_arguments(ode, dependent, independent)
        or _linear(ode, dependent, independent)
        or _second_order_by_emden_fowler(ode, dependent, independent)
        or _by_power_of_x(ode, dependent, independent)
        or _second_order_by_two_terms(ode, dependent, independent)
        or _second_order_by_linear_factor(ode, dependent, independent)
        or _second_order_by_one_term(ode, dependent, independent)
        or _second_order_by_slope_variable(ode, dependent, independent)
        or _second_order_by_five_thirds(ode, dependent, independent)
        or _by_derivative(ode, dependent, independent)
        or _by_square(ode, dependent, independent)
        or _by_power(ode, dependent, independent)
        or _by_schwarzian(ode, dependent, independent)
        or _by_exchange(ode, dependent, independent)
        or _by_first_integral(ode, dependent, independent, search)
        or _by_reduced_curves(ode, dependent, independent)
        or _by_integrals(ode, dependent, independent)
    )


def _by_integrals(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """_by_quadratic_integral and _by_lambda_symmetry; before the latter, with powers
    that are not rational or functions like sinh, _by_named_functions: the integrals
    of such functions can take minutes and gigabytes (PZ 2.6.4.12, 2.8.4.76).

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_integrals(y.diff(x, 2) - 6 * y**2 / x**5, y, x)[0].rhs
    C2 - 1/x
    """
    return (
        _by_quadratic_integral(ode, dependent, independent)
        or (
            _by_named_functions(ode, dependent, independent)
            if not _rational_powers(ode, dependent, independent)
            else []
        )
        or _by_lambda_symmetry(ode, dependent, independent)
    )


def _second_derivative(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> tuple[Expr, Jet, dict[Expr, Expr]] | None:
    """y'' of a second-order ODE that is linear in y'' but not linear, in positive
    symbols, these, and the way back; None for other ODEs.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> second, _, back = _second_derivative(x * y.diff(x, 2) - y.diff(x) ** 2, y, x)
    >>> second.subs(back)
    Derivative(y(x), x)**2/x
    """
    if ode_order(_equation(ode), dependent) != 2 or _linear_form(ode, dependent, independent):
        return None
    e, x, (y, p, q), back = _in_symbols(ode, dependent, independent)
    lead = e.diff(q)
    if lead.has(q):
        return None
    return expand(-e.subs(q, 0) / lead), (x, y, p, q), back


def _lambda_reduced(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[PartialSolution]:
    """The equation that remains of a second-order ODE quadratic in y'
    (lambda_symmetries, #155), or quadratic in x' for x(y): one of first order for y,
    with C1, or a linear one for u(x) or u(s), s = y. [] for other ODEs.

    >>> from sympy import Function, symbols
    >>> x, a = symbols("x a")
    >>> y = Function("y")(x)
    >>> first, second = y.diff(x), y.diff(x, 2)
    >>> _lambda_reduced(second - a * x * exp(y) * first - a * exp(y), y, x)[0].equation
    Eq(-a*x*exp(y(x)) + Derivative(y(x), x), C1)
    >>> (found,) = _lambda_reduced(y * second + first**2 + x * y**2 + 1, y, x)
    >>> print(found.equation, found.substitution)
    Eq(2*x*u(x) + Derivative(u(x), (x, 2)), -1) Eq(u(x), y(x)**2/2)
    >>> (found,) = _lambda_reduced(x * second - first - x**2 * y * first**3, y, x)
    >>> print(found.equation, found.substitution, found.variable)
    Eq(2*s*u(s) + Derivative(u(s), (s, 2)), 0) Eq(u(s), x**2/2) Eq(s, y(x))
    """
    if (given := _second_derivative(ode, dependent, independent)) is None:
        return []
    second, jet, back = given
    for e, own in ((second, jet), x_of_y(second, jet)):
        try:
            found = _of_lambda(e, own, back, _equation(ode))
        except TypeError:
            # SymPy, integrals with symbolic exponents (PZ 3.2.4.140)
            continue
        if found:
            return found
    return []


def _of_lambda(
    second: Expr, jet: Jet, back: dict[Expr, Expr], equation: Expr
) -> list[PartialSolution]:
    """_lambda_reduced for y'' = second or, x and y exchanged in jet, x'' = second."""
    x, _, p, _ = jet
    independent = back[x]
    swapped = bool(independent.is_Function)
    names = _fresh(equation, ["C1", "u", "s"])

    def integral(f: Expr, t: Symbol) -> Expr:
        return _quadrature(f, t, t)

    if (found := lambda_reduction(second, jet, integral)) is not None:
        r, s = first_integral_of(found, x, integral)
        lower = r * found.invariant(1 / p if swapped else p) - s
        return [PartialSolution((), Eq(lower.subs(back), Symbol(names[0])), None)]
    if (linear := linear_in(second, jet, integral)) is None:
        return []
    u, c = linear
    v = Symbol(names[2]) if swapped else independent
    new = Function(names[1])(v)  # pylint: disable=not-callable
    c0, c1, c2 = (k.subs(x, v).subs(back) for k in c)
    left = Eq(new.diff(v, 2) - c2 * new.diff(v) - c1 * new, c0)
    at = Eq(v, independent) if swapped else None
    return [PartialSolution((), left, Eq(new, u.subs(back)), at)]


def _by_quadratic_integral(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, energy: bool = False
) -> list[Solution]:
    """A second-order ODE with one first integral quadratic in y', or in x' for x(y)
    (quadratic_integrals, #155), by quadratures: both signs of the root; [] for
    other ODEs, without energy also where it is the energy of an autonomous ODE: the
    symmetry d/dx gives shorter solutions.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_quadratic_integral(y.diff(x, 2) - 6 * y**2 / x**5, y, x)[0].rhs
    C2 - 1/x
    """
    if (given := _second_derivative(ode, dependent, independent)) is None:
        return []
    second, jet, back = given
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))

    def integral(e: Expr, t: Symbol) -> Expr:
        return _quadrature(e, t, t)

    for e, own in ((second, jet), x_of_y(second, jet)):
        if found := quadratic_solution(e, own, (C1, C2), integral, energy):
            return [Eq(left.subs(back), right.subs(back)) for left, right in found]
    return []


def _by_lambda_symmetry(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A second-order ODE quadratic in y' by the equation of _lambda_reduced,
    if that is solved without a search for symmetries; [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_lambda_symmetry(y * y.diff(x, 2) + y.diff(x) ** 2 - y**2 / 2 + x, y, x)
    [Eq(y(x)**2/2, C1*exp(-x) + C2*exp(x)/2 + x)]
    """
    if not (found := _lambda_reduced(ode, dependent, independent)):
        return []
    lower, u = found[0].equation, found[0].substitution
    if u is not None:
        solved = _linear(lower, u.lhs, u.lhs.args[0])
        at = {} if found[0].variable is None else {u.lhs.args[0]: dependent}
        return [Eq(u.rhs, s.rhs.subs(at)) for s in solved if isinstance(s, Eq)]
    K = Symbol(_fresh(_equation(ode), ["K1"])[0])
    first = lower.rhs
    named, integrals = named_integrals(lower.xreplace({first: K}), dependent, independent)
    try:
        # not all methods: the search for symmetries of this equation takes long
        solutions = _directly_solved(named, dependent, independent) or _first_order_by_inherited(
            named, dependent, independent
        )
    except (NotImplementedError, BasePolynomialError, ValueError):
        # ValueError: SymPy, y in the limit of an integral (PZ 2.9.2.33)
        return []
    own = _constants(solutions) - _equation(ode).free_symbols
    new_names = {c: Symbol(f"C{int(c.name[1:]) + 1}") for c in own}
    return _renamed(_with_integrals(solutions, integrals), new_names | {K: first})


def _with_integrals(solutions: Sequence[Solution], integrals: dict[Any, Any]) -> list[Solution]:
    """The solutions with the integrals that named_integrals has named.

    >>> from sympy import Function, Lambda, symbols
    >>> x, y = symbols("x y")
    >>> G = Function("G1")
    >>> _with_integrals([Eq(y, G(2 * x))], {G: Lambda(x, x**2)})
    [Eq(y, 4*x**2)]
    """
    found = list(solutions)
    for G, integral in integrals.items():
        found = [
            replace(s, x=S(s.x).replace(G, integral), y=S(s.y).replace(G, integral))
            if isinstance(s, ParametricSolution)
            else s.replace(G, integral)
            for s in found
        ]
    return found


def _by_symmetries(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None,
    timeout: float | None,
) -> list[Solution]:
    """The general solution by the generators, by default those of
    lie_symmetries (integrate_ode).

    >>> from sympy import Function, symbols
    >>> x, y_ = symbols("x y")
    >>> y = Function("y")(x)
    >>> _by_symmetries(y.diff(x, 2) - y.diff(x) ** 2 / y, y, x, [(1, 0), (0, y_)], None)
    [Eq(y(x), C2*exp(C1*x))]
    """
    symmetries = None
    if ode_order(_equation(ode), dependent) in (2, 3):
        from delierium.symmetries import LieSymmetries  # pylint: disable=import-outside-toplevel

        try:
            symmetries = LieSymmetries(_equation(ode), dependent, independent, timeout=timeout)
        except BasePolynomialError as error:
            # an arbitrary function of x, y and y' together (PZ 2.9.4.86)
            raise NotImplementedError("no determining equations for this ODE") from error
        if generators is None:
            # a group that is not solvable: the generators cannot integrate
            # the ODE (and may take long to find that out), the canonical form can
            if _symmetry_class(symmetries) in _NOT_SOLVABLE and (
                solved := _lie_solved(ode, dependent, symmetries)
            ):
                return solved
            generators = symmetries.generators()
    try:
        return _integrated(ode, dependent, independent, generators, timeout)
    except NotImplementedError:
        if symmetries is None or not (solved := _lie_solved(ode, dependent, symmetries)):
            raise
        return solved


def _first_order_not_solved(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A first-order ODE with y' in an arbitrary function (contact_solution):
    the relation or curve, [] if it is another ODE or not solved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> _first_order_not_solved(x * y.diff(x) + f(y.diff(x)) - y, y, x)
    [Eq(y(x), C1*x + f(C1))]

    With a relation between two parameters where a quadrature is not inverted:

    >>> g = Function("g")
    >>> ode = x - f(y.diff(x)) * g(x * y.diff(x) - y)
    >>> (curve,) = _first_order_not_solved(ode, y, x)
    >>> curve.x, curve.relation.lhs
    (f(p)*g(q), -Integral(f(_rho), (_rho, p)) + Integral(1/g(_rho), (_rho, q)))
    """
    expression = _equation(ode)
    if ode_order(expression, dependent) != 1:
        return []
    w, jets = _jets(expression, dependent, independent)
    (constant,) = symbols(_fresh(expression, ["C1"]))
    found = contact_solution(
        jets, (independent, w[0], w[1]), constant, lambda f, t: _quadrature(f, t, t)
    )
    if found is None:
        return []
    if found.parameter is None:
        return [Eq(found.x.subs(w[0], dependent), found.y.subs(w[0], dependent))]
    p, q = symbols(_fresh(Tuple(found.x, found.y), ["p", "q"]))
    X, Y = (e.subs(found.parameter, p) for e in (found.x, found.y))
    if found.relation is None:
        return [ParametricSolution(p, X, Y)]
    relation = found.relation.subs({found.parameter: p, found.second: q})
    return [ParametricSolution(p, X.subs(found.second, q), Y.subs(found.second, q), q, relation)]


def _constant_arguments(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A second-order ODE with arbitrary functions of arguments that are
    constant on the solutions (constant_solution, PZ 2.9.6): explicit where
    possible; [] if it is another ODE or not solved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f, F = Function("y")(x), Function("f"), Function("F")
    >>> first, second = y.diff(x), y.diff(x, 2)
    >>> _constant_arguments(f(second) + x * second - first, y, x)
    [Eq(y(x), C1 + C2*x**2 + x*f(2*C2))]
    >>> _constant_arguments(F(x * second, x**2 * second - x * first + y), y, x)
    [Eq(F(C2, -C1*x - C2*x*log(x) + y(x)), 0)]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) != 2 or not equation.has(AppliedUndef):
        return []
    w, jets = _jets(equation, dependent, independent)

    def solutions_of(other: Expr, y: Expr) -> list[Eq]:
        try:
            solutions = _general_solution(other, y, independent)
        except NotImplementedError:
            return []
        return [s for s in solutions if isinstance(s, Eq)]

    constants = symbols(_fresh(equation, ["C1", "C2"]))
    found = constant_solution(jets, independent, w, constants, solutions_of)
    if found is None:
        return []
    slope = found.diff(w[0])
    if found.has(w[0]) and not slope.has(w[0]):
        return [Eq(dependent, expand(w[0] - found / slope))]
    return [Eq(found.subs(w[0], dependent), 0)]


def _by_named_functions(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A second-order ODE without arbitrary functions as a special case of one
    with them (named_functions, PZ 2.2-2.8), or by _by_reduced_curves itself;
    [] if it is another ODE or not solved.

    >>> from sympy import Function, log, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> _by_named_functions(y.diff(x, 2) - log(y) ** n * y.diff(x) ** 2, y, x)
    [Eq(x, C1 + C2*Integral(exp(Integral(-log(_rho)**n, (_rho, _rho))), (_rho, y(x))))]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) != 2 or equation.atoms(AppliedUndef) - {dependent}:
        return []
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(branches) != 1:
        return []
    names = tuple(Dummy(v.name, positive=True) for v in (independent, w[0], w[1]))
    first = dependent.diff(independent)
    second = branches[0].subs(dict(zip((independent, w[0], w[1]), names, strict=True)))
    back = dict(zip(names, (independent, dependent, first), strict=True))
    # not the name of the dependent function
    name = "_g" if str(dependent.func).startswith("_f") else "_f"
    for powers in (False, True):
        general, known = with_arbitrary(second, names, powers, name)
        if not known:
            continue
        other = dependent.diff(independent, 2) - general.subs(back)
        if solutions := _transformed(other, dependent, independent):
            return [_with_known(s, known) for s in solutions]
    return _by_reduced_curves(ode, dependent, independent, arbitrary=False)


def _with_known(solution: Solution, known: Known) -> Solution:
    """The solution with the known values of the arbitrary functions.

    >>> from sympy import Function, sinh, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> _with_known(Eq(y, f(x)), {f: (x, sinh(x))})
    Eq(y(x), sinh(x))
    """
    if isinstance(solution, ParametricSolution):
        relation = solution.relation
        return replace(
            solution,
            x=with_known(solution.x, known),
            y=with_known(solution.y, known),
            relation=None if relation is None else _with_known(relation, known),
        )
    return Eq(with_known(solution.lhs, known), with_known(solution.rhs, known))


def _by_reduced_curves(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, arbitrary: bool = True
) -> list[Solution]:
    """A second-order ODE with arbitrary functions by coordinates s(x, y),
    z(x, y, y') with dz/ds = K(s, z) (reduced_solution, PZ 2.9): a relation
    or a curve; [] if it is another ODE or not solved. arbitrary=False: also
    without arbitrary functions.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> _by_reduced_curves(y.diff(x, 2) - f(x * y.diff(x) - y) / x, y, x)[0].y.func
    <class 'sympy.core.mul.Mul'>
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) != 2:
        return []
    if arbitrary and not equation.atoms(AppliedUndef) - {dependent}:
        return []
    w, jets = _jets(equation, dependent, independent)
    first, last = symbols(_fresh(equation, ["C1", "C2"]))
    found = reduced_solution(
        jets, (independent, w[0], w[1], w[2]), (first, last), lambda f, t: _quadrature(f, t, t)
    )
    solutions: list[Solution] = []
    for c in found:
        if c.parameter is None:
            solutions.append(Eq(c.x.subs(w[0], dependent), c.y.subs(w[0], dependent)))
        else:
            p = Symbol(_fresh(Tuple(c.x, c.y), ["p"])[0])
            solutions.append(ParametricSolution(p, *(e.subs(c.parameter, p) for e in (c.x, c.y))))
    return solutions


def _first_order_by_translation(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """A first-order ODE y' = f(y) or y' = f(x) integrated by the translation
    it admits (d/dx or d/dy): [] if it is of higher order or neither. No
    symmetry search: for y' = f(y) with a symbolic exponent that search
    (ansatz, inherited symmetries) does not finish.

    >>> from sympy import Function, symbols
    >>> x, n = symbols("x n")
    >>> y = Function("y")(x)
    >>> _first_order_by_translation(y.diff(x) - y**n, y, x)
    [Eq(y(x), ((C1 - x)*(n - 1))**(-1/(n - 1)))]
    >>> _first_order_by_translation(y.diff(x) - x * y, y, x)
    []
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 2:
        return []
    for variable, generator in ((independent, (1, 0)), (w[0], (0, 1))):
        if all(not b.has(variable) for b in branches):
            try:
                return _integrated(ode, dependent, independent, [generator])
            except NotImplementedError:
                return []
    return []


def _first_order_by_class(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, exchange: bool = True
) -> list[Solution]:
    """A first-order ODE of a class solved by a transformation (#218,
    ode_classes): a Riccati equation by a particular solution, an Abel
    equation with a constant (or, second kind, linear) invariant, one with
    arbitrary functions by an argument of these (argument_solution), else by
    an integrating factor (exact_solution), else (exchange) the same for x as
    a function of y or of an invariant line (_by_invariant_line). [] if it is
    of higher order, of no such class, or the transformation fails.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _first_order_by_class(y.diff(x) - y**2 + 2 / x**2, y, x)
    [Eq(y(x), -2/x + 1/(x**4*(C1 + 1/(3*x**3))))]
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 2 or len(branches) != 1:
        return []
    (constant,) = symbols(_fresh(_equation(ode), ["C1"]))
    rhs = branches[0]

    def quadrature(f: Expr, t: Symbol) -> Expr:
        return _quadrature(f, t, t)

    names = (independent, dependent, constant)
    solution = _riccati_or_abel(ode, rhs, w[0], names, quadrature)
    if solution is not None:
        return [solution]
    if (found := argument_solution(rhs, independent, w[0], constant, quadrature)) is not None:
        relation = found.xreplace({w[0]: dependent})
        inside = any(z.limits[0][-1].has(dependent) for z in relation.atoms(Integral))
        return [relation if inside else _explicit(relation, dependent)]
    exact = exact_solution(rhs, independent, w[0], dependent, constant, quadrature)
    if exact is not None:
        return [exact]
    exchanged = _by_invariant_line(rhs, w[0], (independent, dependent)) if exchange else None
    return [] if exchanged is None else [exchanged]


def _by_invariant_line(rhs: Expr, w0: Symbol, names: tuple[Symbol, Expr]) -> Eq | None:
    """w0' = rhs = M/N, M and N polynomials (invariant_lines): x as a
    function of t = L, L = w0 or an invariant line w0 - k x - c, solved by
    _first_order_by_class (without a further exchange), t = L(x, y) put back;
    None if none of them is solved.

    >>> from sympy import Function, symbols
    >>> x, w = symbols("x w")
    >>> y = Function("y")(x)
    >>> _by_invariant_line(1 / (x + w), w, (x, y))
    Eq((-x - y(x) - 1)*exp(-y(x)), C1)
    """
    independent, dependent = names
    M, N = fraction(cancel(rhs))
    lines = invariant_lines(M, N, independent, w0)
    if lines is None:
        return None
    t = Dummy("t")
    X = Function("X")(t)  # pylint: disable=not-callable
    for line in [w0, *lines]:
        w_of_t = t + w0 - line  # line = t solved for w0 (line is w0 - k x - c)
        dt = cancel(rhs.subs(w0, w_of_t) - w_of_t.diff(independent))
        if dt == 0:
            continue
        ode = Eq(X.diff(t), cancel(1 / dt).subs(independent, X))
        for relation in _first_order_by_class(ode, X, t, exchange=False):
            if isinstance(relation, Eq):
                return relation.subs(X, independent).subs(t, line.subs(w0, dependent))
    return None


def _riccati_or_abel(
    ode: Expr | Eq,
    rhs: Expr,
    w0: Symbol,
    names: tuple[Symbol, Expr, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Solution | None:
    """w0' = rhs as a Riccati or Abel equation (see _first_order_by_class);
    None if it is neither or not solved."""
    independent, dependent, constant = names
    if (riccati := riccati_coefficients(rhs, w0)) is not None:
        return riccati_solution(*riccati, independent, dependent, constant, quadrature)
    if (first := abel_first_coefficients(rhs, w0)) is not None:
        solution = abel_first_solution(first, independent, dependent, constant, quadrature)
        if solution is not None:
            return solution
        return _abel_first_by_second(ode, first, names, quadrature)
    if (second := abel_second_coefficients(rhs, w0)) is not None:
        solution = abel_second_solution(second, independent, dependent, constant, quadrature)
        if solution is not None:
            return solution
        return _abel_by_table(ode, second, names, quadrature)
    return None


def _abel_first_by_second(
    ode: Expr | Eq,
    coefficients: tuple[Expr, Expr, Expr, Expr],
    names: tuple[Symbol, Expr, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> Solution | None:
    """An Abel equation of the first kind with a particular solution r
    (abel_first_particular): y = r + 1/w gives one of the second kind
    (abel_first_to_second), solved by abel_second_solution or the table;
    None if there is no r or the second kind is not solved."""
    independent, dependent, constant = names
    r = abel_first_particular(coefficients, independent)
    if r is None:
        return None
    second = abel_first_to_second(coefficients, r)
    w = Function("w")(independent)  # pylint: disable=not-callable
    solution = abel_second_solution(second, independent, w, constant, quadrature)
    if solution is not None:
        # the relation in w(x), w = 1/(y - r)
        return solution.subs(w, 1 / (dependent - r))
    for tau, X, W in abel_second_curves(second, independent, constant, quadrature):
        curve = (tau, X, r.subs(independent, X) + 1 / W)
        if curve_satisfies(_equation(ode), curve, independent, dependent, 1):
            return ParametricSolution(*curve)
    return None


def _abel_by_table(
    ode: Expr | Eq,
    coefficients: tuple[Expr, Expr, Expr, Expr],
    names: tuple[Symbol, Expr, Symbol],
    quadrature: Callable[[Expr, Symbol], Expr],
) -> ParametricSolution | None:
    """An Abel equation of the second kind by the handbook's table of
    canonical forms (abel_second_curves): the first curve that satisfies the
    ODE, None if none does."""
    independent, dependent, constant = names
    for curve in abel_second_curves(coefficients, independent, constant, quadrature):
        if curve_satisfies(_equation(ode), curve, independent, dependent, 1):
            return ParametricSolution(*curve)
    return None


def _partial(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
) -> list[PartialSolution]:
    """The PartialSolution of a linear ODE where an equation of order two or
    more remains, by known solutions, else by integrating factors, else []."""
    if generators is not None:
        raise ValueError("partial=True does not use generators")
    form = _linear_form(ode, dependent, independent)
    if form is None:
        return []
    found = partial_solution(*form, independent, dependent, lambda f, t: _quadrature(f, t, t))
    if found is None:
        n = len(form[0])
        constants = symbols(_fresh(_equation(ode), [f"C{k}" for k in range(1, n + 1)]))
        lower = integrated(*form, independent, constants[::-1], lambda f, t: _quadrature(f, t, t))
        if lower is None or len(lower[0]) < 2:
            return []
        b, u = lower
        left = Add(*(e * dependent.diff(independent, k) for k, e in enumerate([*b, S.One])))
        return [PartialSolution((), Eq(left, u), None)]
    if len(form[0]) - len(found.solutions) < 2:
        return []
    return [found]


def _with_arbitrary_functions(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> bool:
    """A second-order ODE with arbitrary functions that is not linear.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f = Function("y")(x), Function("f")
    >>> rest = [f(x) * y, f(y), y**2]
    >>> [_with_arbitrary_functions(y.diff(x, 2) - e, y, x) for e in rest]
    [False, True, False]
    """
    equation = _equation(ode)
    return (
        ode_order(equation, dependent) == 2
        and bool(equation.atoms(AppliedUndef) - {dependent})
        and _linear_form(ode, dependent, independent) is None
    )


def _remaining(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[PartialSolution]:
    """The first-order equation that remains of a second-order ODE with
    arbitrary functions (remaining_equations), [] if none is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y, f, g = Function("y")(x), Function("f"), Function("g")
    >>> first, second = y.diff(x), y.diff(x, 2)
    >>> (found,) = _remaining(second - f(x) * g(first), y, x)
    >>> print(found.equation, found.substitution)
    Eq(Derivative(u(x), x), f(x)*g(u(x))) Eq(u(x), Derivative(y(x), x))
    >>> (found,) = _remaining(second - f(y / x) / x, y, x)
    >>> print(found.equation, found.variable)
    Eq(Derivative(u(s), s), f(s)/(-s + u(s))) Eq(s, y(x)/x)
    """
    equation = _equation(ode)
    w, jets = _jets(equation, dependent, independent)
    names = _fresh(equation, ["s", "u", "C1"])
    s, u, r = Dummy("s"), Dummy("u"), Dummy("r")
    found = reduced_once(
        jets, (independent, w[0], w[1], w[2]), (s, u, r), lambda f, t: _quadrature(f, t, t)
    )
    if found is None:
        return []

    def in_y(e: Expr) -> Expr:
        return e.subs({w[1]: dependent.diff(independent), w[0]: dependent})

    if not isinstance(found, tuple):
        return [PartialSolution((), Eq(in_y(found), Symbol(names[2])), None)]
    at_s, at_u, relation = found
    same = at_s == independent
    v = independent if same else Symbol(names[0])
    new = Function(names[1])(v)  # pylint: disable=not-callable
    rest = (r - relation).expand()
    explicit = not rest.has(r)
    left, right = (r, r - relation) if explicit else (relation, S.Zero)
    back = {u: new, s: v, r: new.diff(v)}
    return [
        PartialSolution(
            (),
            Eq(left.subs(back), right.subs(back)),
            Eq(new, in_y(at_u)),
            None if same else Eq(v, in_y(at_s)),
        )
    ]


def _linear(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A linear ODE of order >= 2 by exponential solutions and reduction of
    order (ode_classes.linear_solution; order 2: a particular solution of its
    Riccati equation, #218); [] if it is no such ODE or none is found.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _linear(x**2 * y.diff(x, 2) - 2 * x * y.diff(x) + 2 * y, y, x)
    [Eq(y(x), C1*x + C2*x**2)]
    """
    found = _linear_form(ode, dependent, independent)
    if found is None:
        return []
    a, R = found
    n = len(a)
    constants = symbols(_fresh(_equation(ode), [f"C{k}" for k in range(1, n + 1)]))
    try:
        solution = linear_solution(
            a, R, independent, dependent, constants, lambda f, t: _quadrature(f, t, t)
        )
        if solution is None:
            lower = integrated(a, R, independent, constants, lambda f, t: _quadrature(f, t, t))
            if lower is not None and len(lower[0]) == 1:
                solution = linear_solution(
                    *lower,
                    independent,
                    dependent,
                    constants[:1],
                    lambda f, t: _quadrature(f, t, t),
                )
    # simplify's polynomial division may fail on large algebraic numbers (PZ 4.1.2.2)
    except BasePolynomialError:
        return []
    return [] if solution is None else [solution]


def _curve(solution: Solution, y: Expr, x: Symbol) -> tuple[Symbol, Expr, Expr] | None:
    """A solution as a curve (parameter, x, y): y = f(x) with the parameter
    x, x = g(y) with the parameter y; None for other relations.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _, X, Y = _curve(Eq(y, x**2), y, x)
    >>> Y == X**2
    True
    """
    if isinstance(solution, ParametricSolution):
        if solution.relation is not None:
            return None
        return solution.parameter, solution.x, solution.y
    p = Dummy("p")
    lhs, rhs = solution.lhs, solution.rhs
    if lhs == y and not rhs.has(y):
        return p, p, rhs.subs(x, p)
    if lhs == x and not (g := rhs.subs(y, p)).has(x):
        return p, g, p
    return None


def _by_square(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 2 linear in w = y**2 (y y''' + 3 y' y'' = w'''/2,
    PZ 3.4.2.24, 4.2.6.65, #218) by _linear; its solutions w = R as
    y**2 = R. [] if it is of first order, not linear in w or unsolved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_square(y * y.diff(x, 3) + 3 * y.diff(x) * y.diff(x, 2) - 1, y, x)
    [Eq(y(x)**2, C1*x + C2*x**2/2 + C3 + x**3/3)]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 2:
        return []
    w = Function(_fresh(equation, ["w"])[0])(independent)  # pylint: disable=not-callable
    transformed = fraction(together(equation.subs(dependent, sqrt(w)).doit()))[0]
    if transformed.has(sqrt(w)):
        return []
    solutions = _linear(transformed, w, independent)
    return [
        Eq(dependent**2, s.rhs)
        for s in solutions
        if isinstance(s, Eq) and s.lhs == w and not s.rhs.has(w)
    ]


def _by_power(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order n >= 3 linear in w = y**k (by_linear.linear_in_power, PZ
    3.4.3.12: k = m + 1) by _linear, as y**k = R; [] otherwise.

    >>> from sympy import Function, symbols
    >>> x, m = symbols("x m")
    >>> y = Function("y")(x)
    >>> first, second, third = (y.diff(x, k) for k in (1, 2, 3))
    >>> left = y**2 * third + 3 * m * y * first * second + m * (m - 1) * first**3
    >>> _by_power(left - y ** (2 - m), y, x)
    [Eq(y(x)**(m + 1), C1*x + C2*x**2/2 + C3 + x**3*(m/6 + 1/6))]
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 3:
        return []
    v, e = _jets(equation, dependent, independent)
    if (found := linear_in_power(e, v, independent)) is None:
        return []
    k, a, rest = found
    W = Function(_fresh(equation, ["w"])[0])(independent)  # pylint: disable=not-callable
    linear = Add(*(c * W.diff(independent, j) for j, c in enumerate(a)), rest)
    return [
        Eq(dependent**k, s.rhs)
        for s in _linear(linear, W, independent)
        if isinstance(s, Eq) and s.lhs == W and not s.rhs.has(W)
    ]


def _by_derivative(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, partial: bool = False
) -> list[Any]:
    """An ODE of second degree whose derivative is linear (by_derivative, PZ 2.8.1.64,
    3.5.4.5); partial: the linear ODE. [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_derivative(2 * y * y.diff(x, 2) - y.diff(x) ** 2 + 4, y, x)
    [Eq(y(x), C1 + C2*x + x**2*(C2 - 2)*(C2 + 2)/(4*C1))]
    """
    equation = _equation(ode)
    w, e = _jets(equation, dependent, independent)
    constants = symbols(_fresh(equation, [f"C{k}" for k in range(1, len(w) + 1)]))
    found = derivative_solution(e, w, independent, dependent, constants, _linear)
    if found is None:
        return []
    if partial:
        return [PartialSolution((), Eq(found[0], 0), None)]
    return [] if found[1] is None else [Eq(dependent, found[1])]


def _by_schwarzian(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, partial: bool = False
) -> list[Any]:
    """2 y' y''' - 3 y''**2 = f(x) y'**2 + g(y) y'**4 and the like
    (by_linear, PZ 3.5.4.7-9) by linear ODEs; partial: these ODEs. [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> left = 2 * y.diff(x) * y.diff(x, 3) - 3 * y.diff(x, 2) ** 2
    >>> _by_schwarzian(left + 4 * y.diff(x) ** 2 - 4 * y.diff(x) ** 4, y, x)[0].rhs
    (C1*exp(-x) + exp(x)/2)/(C2*exp(-x) + C3*exp(x)/2)
    """
    equation = _equation(ode)
    w, e = _jets(equation, dependent, independent)
    if (form := schwarzian_form(e, w, independent)) is None:
        return []
    form = replace(form, f=form.f.subs(w[0], dependent), g=form.g.subs(w[0], dependent))
    names = _fresh(equation, ["v", "s", "u", "w", "C1", "C2", "C3"])
    if partial:
        return [schwarzian_left(form, dependent, independent, names)]
    variables = (dependent, independent, symbols(names[4:]))
    solution = schwarzian_solution(form, *variables, _linear, lambda f, t: _quadrature(f, t, t))
    return [] if solution is None else [solution]


def _exchanged(equation: Expr, dependent: Expr, independent: Symbol, X: Expr) -> Expr:
    """The equation for x = X(t) as a function of t = y: d/dx = (1/X') d/dt.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> y, X = Function("y")(x), Function("X")(t)
    >>> _exchanged(y.diff(x, 2) + y.diff(x) ** 3, y, x, X)
    -Derivative(X(t), (t, 2))/Derivative(X(t), t)**3 + Derivative(X(t), t)**(-3)
    """
    (t,) = X.args
    order = ode_order(equation, dependent)
    derivatives = [t, 1 / X.diff(t)]
    for _ in range(order - 1):
        derivatives.append(derivatives[-1].diff(t) / X.diff(t))
    for k in range(order, 0, -1):
        equation = equation.subs(dependent.diff(independent, k), derivatives[k])
    return equation.subs(dependent, t).subs(independent, X)


def _by_exchange(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """An ODE of order >= 2 that is linear, or linear in x**2, for x as a
    function of y (PZ 2.6.2.3, #218): solved so (_linear, _by_square), the
    solutions x = R(y) or x**2 = R(y). [] otherwise.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_exchange(y.diff(x, 2) + y.diff(x) ** 3, y, x)
    [Eq(x, C1 + C2*y(x) + y(x)**2/2)]
    """
    equation = _equation(ode)
    if ode_order(equation, dependent) < 2:
        return []
    t = Dummy("t")
    X = Function(_fresh(equation, ["X"])[0])(t)  # pylint: disable=not-callable
    exchanged = fraction(together(_exchanged(equation, dependent, independent, X)))[0]
    if exchanged.has(dependent):
        return []
    solutions = _linear(exchanged, X, t) or _by_square(exchanged, X, t)
    return [
        Eq(s.lhs.subs(X, independent), s.rhs.subs(t, dependent))
        for s in solutions
        if isinstance(s, Eq) and not s.rhs.has(X)
    ]


def _by_first_integral(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, search: bool = True
) -> list[Solution]:
    """An exact ODE of order >= 2 (the total derivative of F(x, y, ...,
    y^(n-1)), ode_classes.first_integral; PZ 3.4.3.35, #218): F = C1
    solved by integrate_ode (search=False: without symmetries), its constants
    C2, C3, ... [] otherwise or if the ODE of lower order is not solved.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _by_first_integral(y * y.diff(x, 2) + y.diff(x) ** 2, y, x)
    [Eq(x, C2 + y(x)**2/(2*C1))]
    """
    equation = _equation(ode)
    n = ode_order(equation, dependent)
    if n < 2:
        return []
    ys = symbols(f"_y0:{n + 1}", cls=Dummy)
    plain = equation
    for k in range(n, 0, -1):
        plain = plain.subs(dependent.diff(independent, k), ys[k])
    plain = plain.subs(dependent, ys[0])
    F = first_integral(fraction(together(plain))[0], independent, ys)
    if F is None or not F.has(ys[n - 1]):
        return []
    K = Symbol(_fresh(equation, ["K"])[0])
    reduced = F.subs({ys[k]: dependent.diff(independent, k) for k in range(n)}) - K
    try:
        method = _general_solution if search else _directly_solved
        solutions = method(reduced, dependent, independent)
    except NotImplementedError:
        return []
    own = _constants(solutions) - equation.free_symbols
    new = {c: Symbol(f"C{int(c.name[1:]) + 1}") for c in own}
    return _renamed(solutions, new | {K: Symbol("C1")})


def _second_order_by_emden_fowler(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """A generalized Emden-Fowler equation y'' = A x**n y**m y'**l mapped by
    discrete transformations (emden_fowler.emden_fowler_path, #218) to an
    autonomous, y-free or linear one, or to one with known solutions
    (emden_fowler.emden_fowler_curves, #155), and its solutions mapped back as curves.
    [] if it is no such equation, no chain reaches one, or a step fails.

    >>> from sympy import Function, Rational, symbols
    >>> x, A = symbols("x A")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - A * x**-5 * y**2
    >>> [type(s).__name__ for s in _second_order_by_emden_fowler(ode, y, x)]
    ['ParametricSolution', 'ParametricSolution', 'ParametricSolution', 'ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if (
        len(w) != 3
        or len(branches) != 1
        or not (parameters := emden_fowler_parameters(branches[0], independent, w[0], w[1]))
    ):
        return []
    path = emden_fowler_path(parameters)
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))
    curves = emden_fowler_curves(parameters, path, (C1, C2))
    if found := _on_curves(ode, dependent, independent, curves):
        return found
    if path is None:
        return []
    A, n, m, l = emden_fowler_image(parameters, path)
    image = dependent.diff(independent, 2) - (
        A * independent**n * dependent**m * dependent.diff(independent) ** l
    )
    try:
        solutions = _general_solution(image, dependent, independent)
    except NotImplementedError:
        return []
    curves = [
        emden_fowler_back(curve, path)
        for s in solutions
        if (curve := _curve(s, dependent, independent)) is not None
    ]
    # a solution without a curve: not all of them
    return _on_curves(ode, dependent, independent, curves) if len(curves) == len(solutions) else []


def _by_power_of_x(ode: Expr | Eq, dependent: Expr, independent: Symbol) -> list[Solution]:
    """A modified Emden-Fowler equation y'' = k y'/x + A x**n y**m, k != -1 (handbook
    2.6.1, #276): in z = x**(k + 1) it is y'' = A/(k + 1)**2 z**((n - 2 k)/(k + 1)) y**m,
    solved with a symbol for the coefficient, its solutions mapped back as curves.
    [] if it is no such equation, that one is autonomous (the original is solved by its
    symmetries), or it is not solved.

    >>> from sympy import Function, sqrt, symbols
    >>> x, A = symbols("x A")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) + 2 * y.diff(x) / x - A * x**-5 / sqrt(y)
    >>> [type(s).__name__ for s in _by_power_of_x(ode, y, x)]
    ['ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if (
        len(w) != 3
        or len(branches) != 1
        or not (modified := modified_emden_fowler(branches[0], independent, w[0], w[1]))
    ):
        return []
    (A, n, m, _), power = modified
    a = Dummy("A")
    image = dependent.diff(independent, 2) - a * independent**n * dependent**m
    try:
        solutions = _general_solution(image, dependent, independent)
    except NotImplementedError:
        return []
    names = dict(zip(symbols("C1 C2"), symbols(_fresh(_equation(ode), ["C1", "C2"])), strict=True))
    result: list[Solution] = []
    curves = []
    for s in _renamed(solutions, names):
        if isinstance(s, Eq):
            relation = s.xreplace({dependent: w[0]}).subs(independent, independent**power)
            result.append(relation.subs({a: A, w[0]: dependent}))
        elif s.relation is None:
            X, Y = (e.subs(a, A) for e in (s.x, s.y))
            curves.append((s.parameter, X ** cancel(1 / power), Y))
        else:
            return []
    return [*result, *_on_curves(ode, dependent, independent, curves)]


def _second_order_by_two_terms(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """An equation y'' = y'**l (A x**n1 y**m1 + B x**n2 y**m2) mapped by transformations
    (two_terms.two_term_path, #276) to one with known solutions, and these mapped back as
    curves. [] if it is no such equation, no chain reaches one, or a chain without the
    step to or from the slope does: then it is solved by its symmetries.

    >>> from sympy import Function, symbols
    >>> x, A, B = symbols("x A B")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - y.diff(x) ** 2 * (A * y + B * x)
    >>> [type(s).__name__ for s in _second_order_by_two_terms(ode, y, x)]
    ['ParametricSolution', 'ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if (
        len(w) != 3
        or len(branches) != 1
        or not (terms := two_terms(branches[0], independent, w[0], w[1]))
        or not (chain := two_term_path(terms))
        or not any(name.endswith("slope") for name, _ in chain[0])
    ):
        return []
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))
    return _on_curves(ode, dependent, independent, two_term_curves(*chain, (C1, C2)))


def _second_order_by_linear_factor(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """An equation y'' = A x**n y**m y'**l (y + k x y') (handbook 2.6.3, #276) by
    Legendre's transformation (legendre.legendre_curves) or its first integral and the
    like (linear_factor.linear_factor_curves). [] if it is no such equation or not solved.

    >>> from sympy import Function, symbols
    >>> x, A = symbols("x A")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - A * (y - 2 * x * y.diff(x)) / y**2
    >>> [type(s).__name__ for s in _second_order_by_linear_factor(ode, y, x)]
    ['ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if (
        len(w) != 3
        or len(branches) != 1
        or not (form := linear_factor(branches[0], independent, w[0], w[1]))
    ):
        return []
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))
    for curves in concatenated(
        legendre_curves(form, (C1, C2)),
        linear_factor_curves(form, (C1, C2)),
    ):
        if found := _on_curves(ode, dependent, independent, curves):
            return found
    return []


def _second_order_by_one_term(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """An equation y'' = x**(-2) (k y + A y**m) or y'' = A (a x + b)**n (c x + d)**(-n - m
    - 3) y**m (handbook 2.7, #276), also with x and y exchanged, by the Emden-Fowler
    equation it is equivalent to (one_term.one_term). [] if it is no such equation or not
    solved.

    >>> from sympy import Function, symbols
    >>> x, A, B = symbols("x A B")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - (A * x + B) / (x * y) ** 2
    >>> [type(s).__name__ for s in _second_order_by_one_term(ode, y, x)]
    ['ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if (
        len(w) != 3
        or len(branches) != 1
        or not (form := one_term(branches[0], independent, w[0], w[1]))
    ):
        return []
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))
    return _on_curves(ode, dependent, independent, *one_term_curves(form, (C1, C2)))


def _second_order_by_slope_variable(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """An equation like y'' = A x sinh(y) y'**(3/2) or y'' = A x**n exp(y) y' (handbook
    2.7.2 - 2.7.5, #276), also with x and y exchanged, by an equation for a power or a
    root of y' (slope_variable.slope_variable_curves). [] if it is no such equation or not
    solved.

    >>> from sympy import Function, sin, symbols
    >>> x, A = symbols("x A")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - A * x * y.diff(x) / sin(y) ** 2
    >>> [type(s).__name__ for s in _second_order_by_slope_variable(ode, y, x)]
    ['ParametricSolution', 'ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 3 or len(branches) != 1:
        return []
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))
    alternatives = slope_variable_curves(branches[0], independent, w[0], w[1], (C1, C2))
    return _on_curves(ode, dependent, independent, *alternatives)


def _second_order_by_five_thirds(
    ode: Expr | Eq, dependent: Expr, independent: Symbol
) -> list[Solution]:
    """An equation y'' = (a x**2 + b x + c) y**(-5/3) + k y**(-1/3) (handbook 2.7.1, 2.8.1,
    #276) or one equivalent to it, also with x and y exchanged, by a linear equation of order
    4 for x(t) (five_thirds.five_thirds_curves). [] if it is no such equation or not solved.

    >>> from sympy import Function, Rational, symbols
    >>> x, A, B = symbols("x A B")
    >>> y = Function("y")(x)
    >>> ode = y.diff(x, 2) - (A * x + B) * y ** Rational(-5, 3)
    >>> [type(s).__name__ for s in _second_order_by_five_thirds(ode, y, x)]
    ['ParametricSolution']
    """
    try:
        _, w, branches = _solved(ode, dependent, independent)
    except (NotImplementedError, ValueError):
        return []
    if len(w) != 3 or len(branches) != 1:
        return []
    C1, C2 = symbols(_fresh(_equation(ode), ["C1", "C2"]))
    curves = five_thirds_curves(branches[0], independent, w[0], w[1], (C1, C2))
    # some are real for few values of the parameters only
    return _on_curves(ode, dependent, independent, curves, complex_points=2000)


def _on_curves(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    *alternatives: Iterable[Curve],
    complex_points: int = 40,
) -> list[Solution]:
    """The curves on which the second-order ODE holds: the fractional powers of
    a back transformation may lie on another branch. The real ones of the first
    alternative that has any, all if there are none; complex_points as in curve_is_real.

    >>> from sympy import Function, symbols
    >>> x, t = symbols("x t")
    >>> y = Function("y")(x)
    >>> _on_curves(y.diff(x, 2) - 2, y, x, [(t, t, t**2), (t, t, t**3)])
    [ParametricSolution(parameter=t, x=t, y=t**2)]
    """
    others: list[Solution] = []
    for curves in alternatives:
        real: list[Solution] = []
        for curve in curves:
            kind = curve_is_real(_equation(ode), curve, independent, dependent, 2, complex_points)
            if kind is not None:
                (real if kind else others).append(ParametricSolution(*curve))
        if real:
            return real
    # curves in the complex plane only if there are no others
    return others


def _first_order_by_inherited(
    ode: Expr | Eq, dependent: Expr, independent: Symbol, timeout: float = 10.0
) -> list[Solution]:
    """A first-order ODE integrated by inherited_symmetries (#158): [] if it
    is of higher order, holds arbitrary functions (their derivatives make
    the second-order equation large), the Janet basis of the derivative
    takes longer than timeout seconds, or no inherited symmetry integrates
    it. Usually much faster than the ansatz of lie_symmetries for the
    infinite algebra of a first-order ODE.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _first_order_by_inherited(y.diff(x) - 2 * y / x, y, x)
    [Eq(y(x), C1*x**2)]
    >>> _first_order_by_inherited(y.diff(x, 2), y, x)
    []
    """
    # pylint: disable=import-outside-toplevel  # first_order imports symmetries
    from delierium.first_order import inherited_symmetries
    from delierium.janet_basis import LimitExceededError

    equation = _equation(ode)
    if ode_order(equation, dependent) != 1 or any(
        f != dependent for f in equation.atoms(AppliedUndef)
    ):
        return []
    try:
        generators = inherited_symmetries(equation, dependent, independent, timeout=timeout)
        return _integrated(ode, dependent, independent, generators) if generators else []
    except (NotImplementedError, LimitExceededError, ValueError):
        return []


# the classes of second and third order whose groups are not solvable (Schwarz,
# Theorem 6.4): sl(3), sl(2), sl(2), the groups of v''' = 0 and of the
# Schwarzian derivative
_NOT_SOLVABLE = frozenset({"S^2_8", "S^2_{3,1}", "S^2_{3,2}", "S^3_7", "S^3_6"})


def _symmetry_class(symmetries: Any) -> str | None:
    """The symmetry class of a LieSymmetries, None if it is not found.

    >>> from sympy import Function, symbols
    >>> from delierium.symmetries import LieSymmetries
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _symmetry_class(LieSymmetries(y.diff(x, 2), y, x))
    'S^2_8'
    """
    try:
        return symmetries.symmetry_class()
    except (NotImplementedError, ValueError):
        return None


def _lie_solved(ode: Expr | Eq, y: Expr, symmetries: Any) -> list[Solution] | None:
    """lie_solve, None if it fails in any way: it is tried in addition to
    the generators, and its failure means only that it does not help.

    >>> from sympy import Function, symbols
    >>> from delierium.symmetries import LieSymmetries
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _lie_solved(y.diff(x, 2), y, LieSymmetries(y.diff(x, 2), y, x))
    [Eq(y(x), C1*x + C2)]
    """
    try:
        return lie_solve(ode, y, symmetries)
    except Exception:  # pylint: disable=broad-exception-caught
        return None


def _integrated(
    ode: Expr | Eq,
    dependent: Expr,
    independent: Symbol,
    generators: Sequence[Generator] | None = None,
    timeout: float | None = None,
) -> list[Solution]:
    """integrate_ode by the generators alone, without lie_solve.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> _integrated(y.diff(x, 2), y, x, [(1, 0), (0, 1)])
    [Eq(y(x), C1*x + C2)]
    """
    expression, w, branches = _solved(ode, dependent, independent)
    if generators is None:
        from delierium.symmetries import LieSymmetries  # pylint: disable=import-outside-toplevel

        generators = LieSymmetries(expression, dependent, independent, timeout=timeout).generators()
    gens = _independent(_generators(generators, dependent, w[0]), independent, w[0])
    result: list[Solution] = []
    for rhs in branches:
        integration, relations = _integration(_Level(independent, w, rhs, gens))
        for relation in relations:
            constants = sorted(integration.used, key=str)
            if isinstance(relation, ParametricSolution):
                result.append(_named(relation, constants))
                continue
            relation = _explicit(relation.subs(w[0], dependent), dependent)
            result.append(
                _renumbered(Eq(relation.lhs, _absorbed(relation.rhs, constants)), constants)
            )
    return result


def _integration(level: _Level) -> tuple[_Integration, list[Solution]]:
    """The level solved by the generators alone, else also with the reduced
    ODEs integrated anew (Hydon 6.2, #43): that may take long, and the first
    try keeps the solutions and their time where it is not needed.

    >>> from sympy import symbols
    >>> x, w0, w1, w2, w3 = symbols("x w0 w1 w2 w3")
    >>> _integration(_Level(x, [w0, w1, w2, w3], w2 / x, [(0, 1)]))[1]
    [Eq(w0, C1*x + C2*x**3/6 + C3)]
    """
    try:
        integration = _Integration()
        return integration, integration.solve(level)
    except NotImplementedError:
        integration = _Integration(anew=True)
        return integration, integration.solve(level)


def _named(curve: ParametricSolution, constants: Sequence[Symbol]) -> ParametricSolution:
    """The curve with the parameter p (or p1, ... if p occurs) and the
    constants absorbed and renumbered.

    >>> from sympy import exp, symbols
    >>> q, c2, c5 = symbols("q C2 C5")
    >>> _named(ParametricSolution(q, q + c5, exp(c2 + q)), [c2, c5])
    ParametricSolution(parameter=p, x=C2 + p, y=C1*exp(p))
    """
    name = _fresh(curve.x + curve.y, ["p"])[0]
    p = Symbol(name)
    # both at once: a constant is absorbed only if it occurs in exponentials in both
    pair = Tuple(curve.x, curve.y).xreplace({curve.parameter: p})
    named = _renumbered(_absorbed(pair, constants), constants)
    return ParametricSolution(p, named[0], named[1])


def _renumbered[B: Basic](relation: B, constants: Sequence[Symbol]) -> B:
    """The constants of relation renamed C1, C2, ... in their order.

    >>> from sympy import Eq, symbols
    >>> x, c1, c3 = symbols("x C1 C3")
    >>> _renumbered(Eq(x, c1 + c3), [c1, c3])
    Eq(x, C1 + C2)
    """
    present = sorted((c for c in constants if relation.has(c)), key=lambda c: int(c.name[1:]))
    return relation.xreplace({c: Symbol(f"C{k + 1}") for k, c in enumerate(present)})


def _explicit(relation: Eq, y: Expr) -> Eq:
    """y = ... if relation has a single solution for y, else relation.

    >>> from sympy import Eq, Function, log, symbols
    >>> x, c = symbols("x c")
    >>> y = Function("y")(x)
    >>> _explicit(Eq(log(y), c * x), y)
    Eq(y(x), exp(c*x))
    """
    if relation.lhs == y and relation.rhs.has(Integral) and not relation.rhs.has(y):
        # solve would evaluate the integral, which may not end (PZ 2.6.2.57)
        return relation
    try:
        solutions = solve(relation, y)
    except NotImplementedError:
        return relation
    if len(solutions) == 1 and not solutions[0].has(Integral):
        return Eq(y, solutions[0])
    return relation


def _dimension_and_order(symmetry_class: str) -> tuple[int, int]:
    """The order of the equations of a symmetry class and the dimension of
    their symmetry group, from its name S^order_{dimension,k}.

    >>> _dimension_and_order("S^2_{3,1}"), _dimension_and_order("S^3_7")
    ((3, 2), (7, 3))
    """
    match = re.fullmatch(r"S\^(\d+)_\{?(\d+)(,\d+)?\}?", symmetry_class)
    if match is None:
        raise ValueError(f"not a symmetry class: {symmetry_class}")
    return int(match.group(2)), int(match.group(1))


def _constants(relations: Sequence[Solution]) -> set[Symbol]:
    """The integration constants C1, C2, ... in relations.

    >>> from sympy import symbols
    >>> u, C1, C2 = symbols("u C1 C2")
    >>> sorted(_constants([Eq(u, C1 + C2 * u)]), key=str)
    [C1, C2]
    """
    symbols_ = set().union(*(r.free_symbols for r in relations))
    return {s for s in symbols_ if re.fullmatch(r"C\d+", s.name) is not None}


def _canonical_solutions(equation: Expr, v: Expr, order: int) -> list[Solution]:
    """The general solution of a canonical form in v(u): integrate_ode, or
    dsolve if that fails; NotImplementedError unless it has order
    constants (dsolve may give a particular solution only).

    >>> from sympy import Function, Symbol
    >>> u = Symbol("u")
    >>> v = Function("v")(u)
    >>> _canonical_solutions(v.diff(u, 2), v, 2)
    [Eq(v(u), C1*u + C2)]
    """
    u = v.args[0]
    solutions: list[Solution]
    try:
        # not integrate_ode: its fallback would come back here
        solutions = _integrated(equation, v, u)
    except NotImplementedError:
        solved = dsolve(equation, v)
        solutions = solved if isinstance(solved, list) else [solved]
    if not solutions or any(len(_constants([s])) < order for s in solutions):
        raise NotImplementedError(f"no general solution of the canonical form {equation}")
    return solutions


def lie_solve(ode: Expr | Eq, y: Expr, symmetries: Any = None) -> list[Solution]:
    """The general solution of a second or third order ODE in y(x) by the
    canonical form of its symmetry class (see the module docstring, 4.): Eq(y, ...)
    where y can be solved for, implicit relations or ParametricSolution otherwise, with constants
    C1, C2, ... NotImplementedError if the class has too few symmetries or
    its canonical form is not found or not solved. symmetries: the
    LieSymmetries of ode, if already computed.

    Hydon, Example 4.1, a linear equation: the eight point symmetries of
    y'' = 0 (class S^2_8; sl(3) is not solvable):

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> lie_solve(y.diff(x, 2) - (3 / x - 2 * x) * y.diff(x) - 4 * y, y)
    [Eq(y(x), C1*exp(-x**2)/(2*C2) + x**2/(2*C2) - 1/(2*C2))]

    y''' = 3 y''**2/(2 y') - 2 w**2 y' (class S^3_6, the Schwarzian derivative):

    >>> w = symbols("w", positive=True)
    >>> lie_solve(y.diff(x, 3) - 3 * y.diff(x, 2) ** 2 / (2 * y.diff(x)) + 2 * w**2 * y.diff(x), y)
    [Eq(y(x), (2*C1*C3*w*exp(2*w*x) + C1 + 2*C2*w*exp(2*w*x))/(2*C3*w*exp(2*w*x) + 1))]
    """
    ode = _equation(ode)
    form = canonical_form(ode, y, symmetries)
    dimension, order = _dimension_and_order(form.symmetry_class)
    if dimension < order:
        raise NotImplementedError(f"{form.symmetry_class}: too few symmetries to integrate")
    if form.equation is None:
        raise NotImplementedError(f"{form.symmetry_class}: x and y not solved for")
    # fresh names: the dependent function may be called u or v
    u = Dummy("u")
    v = Function("v")(u)  # pylint: disable=not-callable
    equation = form.equation.xreplace({Symbol("u"): u})
    return back_transform(_canonical_solutions(equation, v, order), (form.sigma, form.rho), y, v)


def back_transform(
    solutions: Solution | Iterable[Solution],
    transformation: tuple[Expr, Expr],
    y: Expr,
    v: Expr,
) -> list[Solution]:
    """Solutions of transform_ode(ode, y, transformation, v) as solutions of ode
    (MathLie's BackTrafoCanonical, #192): an Eq in u and v(u) becomes the
    relation sigma(x, y), rho(x, y) in their place, solved for y where it has a
    single solution; a curve u(p), v(p) becomes the curves x(p), y(p) with
    sigma(x, y) = u(p), rho(x, y) = v(p) (NotImplementedError if these are not
    solved for x and y). transformation = (sigma, rho) in x and y(x) or a
    symbol named like y.

    >>> from sympy import Eq, Function, log, symbols
    >>> x, u, p, c1, c2 = symbols("x u p C1 C2")
    >>> y, v = Function("y")(x), Function("v")(u)
    >>> back_transform(Eq(v, c1 + c2 * u), (log(x), y / x), y, v)
    [Eq(y(x), x*(C1 + C2*log(x)))]
    >>> back_transform(ParametricSolution(p, p, p**2), (y, x), y, v)
    [ParametricSolution(parameter=p, x=p**2, y=p)]
    """
    if isinstance(solutions, Eq | ParametricSolution):
        solutions = [solutions]
    x, u = y.args[0], v.args[0]
    ys, V = plain_symbol(y), Dummy("v")
    sigma, rho = (e.xreplace({y: ys}) for e in transformation)
    result: list[Solution] = []
    for s in solutions:
        if isinstance(s, ParametricSolution):
            result.extend(_through(s, sigma, rho, x, ys))
            continue
        relation = s.xreplace({v: V}).xreplace({u: sigma, V: rho}).xreplace({ys: y})
        result.append(_explicit(relation, y))
    return result


def _through(
    curve: ParametricSolution, r: Expr, s: Expr, x: Symbol, y: Symbol
) -> list[ParametricSolution]:
    """The curves x(p), y(p) with r(x, y) = curve.x, s(x, y) = curve.y;
    NotImplementedError if r, s are not solved for x, y (the curve
    expressions are kept out of solve: they may hold integrals).

    >>> from sympy import exp, symbols
    >>> x, y, p = symbols("x y p")
    >>> _through(ParametricSolution(p, p, p), x, exp(y), x, y)
    [ParametricSolution(parameter=p, x=p, y=log(p))]
    """
    a, b = Dummy("a"), Dummy("b")
    message = f"r = {r}, s = {s} not solved for {x}, {y}"
    try:
        solutions = solve([r - a, s - b], [x, y], dict=True)
    except NotImplementedError as e:
        raise NotImplementedError(message) from e
    values = {a: curve.x, b: curve.y}
    curves = [
        replace(curve, x=z[x].xreplace(values), y=z[y].xreplace(values))
        for z in solutions
        if x in z and y in z
    ]
    if not curves:
        raise NotImplementedError(message)
    return curves
