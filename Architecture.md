# Architecture

delierium has one main path: equation → determining equations → Janet basis → dimension,
Lie algebra and generators. Everything else either builds on the result (integration,
invariants, classes, canonical forms, reductions, optimal systems) or catches input the
main path cannot take.

## Overview

1. **Determining equations** (`infinitesimals.py`): prolong the vector field, evaluate on
   the equation, split by the jet variables. Main route: one polynomial ring
   (`_ring_determining_equations`). `determining.py` takes them on: their Janet basis
   (`determining_janet_basis`, `janet_basis_from_ode(s)`), comparison with published
   bases (`is_janet_basis_of_ode(s)`), verification of generators (`verify_symmetries`);
   `infinitesimals.py` re-exports these names.
2. **Janet basis** (`janet_basis.py`, `lhdp.py`, `involutive.py`, `multipliers.py`, `coefficients.py`,
   `matrix_order.py`): complete the linear homogeneous system; the rank is the dimension
   of the symmetry algebra.
3. **Lie algebra without solving** (`lie_algebra.py`): structure constants from the Janet
   basis alone (`LieAlgebra.from_janet_basis`), type by `lie_algebra_types.py`.
4. **Generators** (`solve.py`): solve the determining equations by a chain of steps,
   ending in an ansatz.
5. **Front door** (`symmetries.py`): `LieSymmetries` / `lie_symmetries` combine 1–4
   lazily; each step is computed on first access.

The applications take generators or the Janet basis as input; they never touch the
equation-side machinery again, except `verify_symmetries`.

![Module map](architecture.svg)

## Main algorithms

The core is Schwarz's method (Algorithmic Lie Theory, 2008): Janet bases of the linear
determining system, read without solving it. The functions below run for every equation.

| Step | Module |
| --- | --- |
| [Determining equations, ODE/PDE](#determining-equations-odepde) | `infinitesimals.py` |
| [Prolongation (symbolic)](#prolongation-symbolic) | `infinitesimals.py` |
| [Janet basis](#janet-basis) | `janet_basis.py` |
| [Janet division](#janet-division) | `multipliers.py` |
| [Ranking](#ranking) | `matrix_order.py` |
| [Coefficient arithmetic](#coefficient-arithmetic) | `coefficients.py` |
| [Dimension and type](#dimension-and-type) | `janet_basis.py` |
| [Lie algebra](#lie-algebra) | `lie_algebra.py` |
| [Generators](#generators) | `solve.py` |
| [Front door](#front-door) | `symmetries.py` |
| [Contact symmetries](#contact-symmetries) | `contact_symmetries.py` |

### Determining equations, ODE/PDE

**Modules:** `infinitesimals.py`  
**Functions:** `determining_system`, `overdetermined_system_ode/odes/pde/pdes`,
`_ring_determining_equations`, `_JetSpace`, `_jet_coefficients`

Prolongation pr X in one sparse polynomial ring of jet coordinates, only the components eta<sub>J</sub>
of the derivatives in the equation (and those they are computed from); on N = 0 by
substitution or pseudo-remainder in the highest derivative; coefficients by jet monomials

### Prolongation (symbolic)

**Modules:** `infinitesimals.py`  
**Functions:** `prolongation`, `prolonged_infinitesimals`, `_prolonged_cached`

* Extended infinitesimals eta^(k) by total derivatives, cached per variables, infinitesimals
  and order (not per equation);
  * used for systems of ODEs and PDEs (`system_reduction.py`, `_pde_system_reduction`: one
    leader per equation, of distinct dependent variables, its derivatives replaced; the
    choices of leaders are tried, highest first, until one admits an orderly ranking in which
    every derivative in a value, not only the reducible ones, is below its leader
    (termination, #176); no integrability conditions) and as the expression-level route

### Janet basis

**Modules:** `janet_basis.py`, `lhdp.py`, `involutive.py`  
**Functions:** `JanetBasis`, `_completion` / `_completion_step`, `complete_system` (Algorithm
C1), `integrability_conditions_by_function`, `minimize`; in `lhdp.py`: `Dterm`, `LHDP`,
`reorder`, `reduce_by_system`, `autoreduce`; in `involutive.py`: `involutive_completion`

* Completion of the linear homogeneous system: `_completion` first runs Gerdt–Blinkov's
  incremental completion (`involutive.py`, `_InvolutiveCompletion`, #199): equations and
  prolongations by nonmultipliers in a `PriorityQueue`, lowest leading derivative first,
  reduced involutively (`_involutive_reduce`), tails reduced on insertion, criterion C2 as a
  heuristic;
  * if its coefficients grow past `GB_GROWTH_TERMS` it gives up.
* Then `_completion_step` (autoreduce, complete, integrability conditions over nonmultipliers)
  on immutable states, which confirms the result (one pass, except in 5 catalogue systems),
  then the minimal reduced basis.
* `lhdp.py` holds the terms and differential polynomials, reduction and autoreduction;
  `janet_basis.py` re-exports them.
* `_autoreduce` keeps, per equation, the leading derivatives known not to reduce it
  (`_Irreducible`, #176), and skips the head an unchanged pass already reduced by (`skip` of
  `_reduce_by_system`).
* If a reduction makes the coefficients grow (`_check_growth`), `_autoreduce` starts again
  smallest equation first (`_autoreduce_smallest_first`), except with arbitrary functions in
  the coefficients (`Context.arbitrary_functions`) (#139).
* Optional limits (`timeout`, `max_order`, `max_terms`) and a `progress` callback: `_Limits` on
  `Context.limits`, checked for every term of a reduction and after every pass,
  `LimitExceededError` carries the `Progress`

### Janet division

**Modules:** `multipliers.py`  
**Functions:** multipliers, Janet classes, minimal completion, `JanetTree`

Multiplier/nonmultiplier variables of the leading derivatives (exponent vectors); `JanetTree`
(#161) gives all multipliers in one walk and the Janet divisor along one path

### Ranking

**Modules:** `matrix_order.py`  
**Functions:** `Mgrevlex`, `Context`

Term order of derivatives as a weight matrix

### Coefficient arithmetic

**Modules:** `coefficients.py`  
**Functions:** `Coeff`, `fresh_field`, `primitive`, `cofactors`

Coefficients as elements of one rational function field (python-flint gcd); exact zero test

### Dimension and type

**Modules:** `janet_basis.py`  
**Functions:** `JanetBasis.rank`, `type`, `janet_type`, `parametric_derivatives`

Dimension = number of parametric derivatives; Schwarz's Janet type J(r)<sub>n,k</sub>

### Lie algebra

**Modules:** `lie_algebra.py`, `lie_algebra_types.py`  
**Functions:** `LieAlgebra.from_janet_basis`, `VectorField`, `_normal_forms`, `_jets_at_point`

Structure constants from jets of the generic solution at a point; type in Lie's classification
up to dimension 4

### Generators

**Modules:** `solve.py`  
**Functions:** `solve_determining_equations`, `default_steps`, `run_steps`, `SolverState`

Step chain: `integrate_one_term`, `solve_linear_ode`, `solve_euler_ode`, `solve_algebraic`,
`integrate_known`, final `ansatz`; each generator checked by `_satisfies`

### Front door

**Modules:** `symmetries.py`  
**Functions:** `LieSymmetries`, `lie_symmetries`

Lazy combination of the steps; `verify_symmetries` checks a generator against the equation

### Contact symmetries

**Modules:** `contact_symmetries.py`  
**Issue:** #157

`contact_symmetries(ode, y, x)` for one ODE of order n ≥ 3 (order 2 has infinitely many):

* one unknown function, the characteristic W(x, y, p), p = y′: ξ = −W<sub>p</sub>, η = W − p W<sub>p</sub>,
  ζ = W<sub>x</sub> + p W<sub>y</sub>; a point symmetry if W is linear in p;
* determining equation DⁿW = Σ f<sub>y⁽ᵏ⁾</sub> DᵏW on the solutions, split by y″, …, y⁽ⁿ⁻¹⁾ with
  `split_jet_coefficients` (y″, … as derivatives of a dummy function, p is a coordinate);
* Janet basis, dimension and generators by the same code as for point symmetries; the roots of
  the factors in the basis' denominators (√(1 + p²) for circles) are tried first in the ansatz;
* `vector_field(W)` on (x, y, p), `algebra()` from these fields, `verify(W)`.

## Applications

Built on the main path, each a main algorithm of its own:

| Application | Module |
| --- | --- |
| [Symmetry class](#symmetry-class) | `symmetry_classes.py` |
| [Canonical form](#canonical-form) | `canonical_forms.py` |
| [Integration, order reduction](#integration-order-reduction) | `integration.py`, `generator_reduction.py`, `quadratures.py`, `ode_basics.py` |
| [Inherited symmetries of first-order ODEs](#inherited-symmetries-of-first-order-odes) | `first_order.py` |
| [ODE classes by transformations](#ode-classes-by-transformations) | `ode_classes.py`, `emden_fowler.py`, `two_terms.py`, `legendre.py`, `linear_factor.py`, `one_term.py`, `slope_variable.py`, `five_thirds.py` |
| [First-order ODEs with arbitrary functions of x and y](#first-order-odes-with-arbitrary-functions-of-x-and-y) | `function_arguments.py` |
| [First-order ODEs with arbitrary functions of y′](#first-order-odes-with-arbitrary-functions-of-y) | `contact_curves.py` |
| [Second-order ODEs F(u, v, …) = 0, arguments constant on the solutions](#second-order-odes-fu-v---0-arguments-constant-on-the-solutions) | `constant_arguments.py` |
| [Second-order ODEs with arbitrary functions by two quadratures](#second-order-odes-with-arbitrary-functions-by-two-quadratures) | `reduced_curves.py` |
| [Second-order ODEs with known functions](#second-order-odes-with-known-functions) | `named_functions.py` |
| [The first-order equation that remains of these](#the-first-order-equation-that-remains-of-these) | `remaining_equations.py` |
| [Second-order ODEs quadratic in y′: λ-symmetries](#second-order-odes-quadratic-in-y-λ-symmetries) | `lambda_symmetries.py` |
| [Second-order ODEs with a quadratic first integral](#second-order-odes-with-a-quadratic-first-integral) | `quadratic_integrals.py` |
| [Nonlinear ODEs of order ≥ 3 by one order less](#nonlinear-odes-of-order--3-by-one-order-less) | `order_reductions.py` |
| [Nonlinear ODEs in G(d/dx) y](#nonlinear-odes-in-gddx-y) | `operator_reductions.py` |
| [First integrals of nonlinear ODEs of order ≥ 3](#first-integrals-of-nonlinear-odes-of-order--3) | `first_integrals.py` |
| [Nonlinear ODEs by linear ones](#nonlinear-odes-by-linear-ones) | `by_linear.py` |
| [Nonlinear ODEs with a linear derivative](#nonlinear-odes-with-a-linear-derivative) | `by_derivative.py` |
| [Point transformations](#point-transformations) | `canonical_forms.py` |
| [lie_solve](#lie_solve) | `integration.py` |
| [Invariants, canonical coordinates](#invariants-canonical-coordinates) | `invariants.py` |
| [Similarity reduction](#similarity-reduction) | `reduction.py` |
| [Optimal systems](#optimal-systems) | `optimal_systems.py` |
| [Group classification](#group-classification) | `classification.py` |
| [Thomas decomposition](#thomas-decomposition) | `thomas.py` |
| [Differential Thomas decomposition](#differential-thomas-decomposition) | `differential_thomas.py` |
| [Linear differential operators](#linear-differential-operators) | `linear_operators.py` |
| [Hyperexponential integrals](#hyperexponential-integrals) | `hyperexponential.py` |
| [Partial results of linear ODEs](#partial-results-of-linear-odes) | `partial_solutions.py` |
| [Linearization of ODEs](#linearization-of-odes) | `linearization.py` |
| [Branches of an ODE](#branches-of-an-ode) | `symmetries.py` |
| [Scaling symmetries](#scaling-symmetries) | `scaling.py` |

### Symmetry class

**Modules:** `symmetry_classes.py`  
**Input:** Janet basis, Lie algebra  
**Issues:** #12

Schwarz Thms 5.8–5.17 by invariants of the algebra and 1-jets

### Canonical form

**Modules:** `canonical_forms.py`, `riccati.py`  
**Input:** Janet basis coefficients  
**Issues:** #13

Schwarz Thms 6.7–6.33: sigma, rho from coefficient systems

### Integration, order reduction

**Modules:** `integration.py` (`integrate_ode`, the order of the methods, the way back up),
`generator_reduction.py` (one order less by a generator, which one first), `quadratures.py`
(∫ f dt: the methods of `integrate` that are safe for f), `ode_basics.py` (jet symbols, solving for
the highest derivative, linear form), `lower_equations.py` (what remains with `partial=True`)  
**Input:** generators  
**Issues:** #43, #14

* Reduction level by level by the algebra's structure, quadratures; `ParametricSolution` x(p),
  y(p) where a first integral is not solved for the derivative.
* When that fails, `_integration` runs again with `_Integration(anew=True)`: a reduced ODE
  without inherited symmetries is integrated on its own (`_anew`, Hydon 6.2: hidden
  symmetries), its symmetries limited by `_ANEW_TIMEOUT`; first order by translation, class
  and inherited symmetries.
* `_branches` skips `solve` on relations with the derivative in an inverse trig function and
  in log or exp (Lambert W)

### Inherited symmetries of first-order ODEs

**Modules:** `first_order.py`  
**Input:** first-order ODE or system  
**Issues:** #158

`inherited_symmetries`: generators of the differentiated equations, the constant combinations
the first-order ones admit (null space at random points, `_RationalAtPoints`, checked
exactly), closed under brackets up to a limit; `integrate_ode` tries them first (Janet basis
timeout 10 s)

### ODE classes by transformations

**Modules:** `ode_classes.py`, `emden_fowler.py`, `two_terms.py`, `legendre.py`, `linear_factor.py`, `one_term.py`, `slope_variable.py`, `five_thirds.py`, `kernel_factors.py`, `abel_table.py`, `integration.py`  
**Input:** ODEs of order 1, Emden–Fowler, linear of any order, some nonlinear of order ≥ 2  
**Issues:** #218

*First order*

* Riccati y′ = P y² + Q y + R: particular solution k b, else -Q/P - k b, from an ansatz (terms
  of the coefficients), then y = y₀ + 1/v, two quadratures.
* Abel equations of the first kind y′ = f₃ y³ + … and second kind (y + g) y′ = f₂ y² + f₁
  y + f₀: linear changes of y and x to the canonical forms z′ = z³ + Φ(ξ), w w′ − w = Φ(ξ);
  solved when Φ is constant (separable) or, second kind, linear in ξ (homogeneous); the tests
  need no quadrature.
* Otherwise, second kind z z′ = F₁ z + c, c constant: u = z − G, G = ∫F₁, gives
  dx/du = (u + G(x))/c, and for G = c₁ e^(kx) + c₀ + c₋₁ e^(−kx) (also cosh, sin) v = e^(kx)
  solves a Riccati equation in u, linearized to U″ − Q U′ + P R U = 0 and solved as below
  (Hermite type).
* Then, second kind with ξ(x) invertible: Φ(ξ), also Φ(ξ − β) for the free constant of ξ (β
  from the bases p ξ + q of fractional powers), is matched against the handbook's table of
  solvable canonical forms (`abel_table.TABLE`, 1.3.1-2: 43 equations, parametric curves in
  Bessel functions, elliptic and other integrals, signs ± as a symbol s; misprints corrected
  by fitting A along the curves) — a shape filter (kinds of t-terms, growth for large t)
  before solving for the entry's parameters (coefficients of t-factors by elimination,
  `match`, values at points for unknowns inside roots);
  * the first mapped-back curve that satisfies the ODE is returned.
* First kind without a constant invariant: a particular solution r = k b (b from the
  coefficients, k a common root of the residual) and y = r + 1/w give the second kind w
  w′ = −G₁ w² − G₂ w − f₃, solved as above.
* Last, y′ = M/N with an integrating factor μ(z) of M dx − N dy, z one of x, y, x ∓ y, x² ∓
  y², x y, y/x ((P<sub>y</sub> − Q<sub>x</sub>)/(Q z<sub>x</sub> − P z<sub>y</sub>) a function of z): the potential F = C₁, integrated
  in z at fixed y (x = u + y, …: exp(a/(x − y)) only integrates in u), else in x.
* Then, M and N polynomials of degree ≤ 3: x as a function of t = y or of an invariant line
  t = y − k x − c (M − k N vanishes on it; k, c by `solve`), solved the same way once
  (Riccati, Abel, integrating factor), t = L(x, y) put back.
* `integrate_ode` tries these before the inherited symmetries (the symmetry search of a
  Riccati equation is slow).

*Generalized Emden–Fowler, second order* (`emden_fowler.py`)

* Generalized Emden–Fowler y″ = A xⁿ yᵐ (y′)ˡ (second order, before the symmetry search):
  breadth-first search over the swap x ↔ y, x = 1/t with y = w/t (l = 0) and the Bäcklund
  transformation of order 3 (`emden_fowler_path`) to an autonomous, y-free or linear image (Bessel
  functions), or to one of three with known curves (`_ROOTS`: 2.3.1.9, 11, 20);
  * `emden_fowler_curves` (#155): the image with a number for A, solved by one quadrature; its
    curves mapped back with their slope y′ by powers only, nothing differentiated; A put in at
    the end by a scaling of x or y;
  * sums in a curve are named by positive symbols, else SymPy makes Abs of the root of a square;
  * a curve is kept if it satisfies the ODE at two random points (fractional powers hold on one
    branch); curves with real points before complex ones (`curve_is_real`,
    zero relative to the largest term of the equation);
  * without such a curve: the image solved by `integrate_ode` with A, mapped back
    (`emden_fowler_back`).
* Modified y″ = k y′/x + A xⁿ yᵐ (#276): z = xᵏ⁺¹ removes the y′ term (`modified_emden_fowler`),
  the equation in z solved by `integrate_ode` with a symbol for A, x = z^(1/(k+1)) put back
  (`_by_power_of_x`); not if it is autonomous in z (the symmetries give shorter solutions).
* Two terms, y″ = (y′)ˡ (A x^n₁ y^m₁ + B x^n₂ y^m₂) (`two_terms.py`, #276):
  * steps (`two_term_path`, breadth-first): the swap, x = 1/t with y = w/t (l = 0), and for
    y″ = (y′)ˡ (A xᵃ y + B xᵇ) the equation of u = (y′)^(1−l) in t = xᵃ⁺¹, which has no u′, and its
    inverse; a chain without one of these two is left to the symmetries (shorter solutions);
  * ends: autonomous; autonomous in s for x = eˢ, y = e^(s/2) w; Airy's equation with a constant;
  * the curves mapped back with their slope, nothing differentiated, and checked
    (`two_term_curves`, `_second_order_by_two_terms`). `SPECIAL` in `ode_classes.py`: Airy and
    Bessel functions for lambdify with mpmath, cached.
* A factor linear in y′, y″ = A xᴺ⁻¹ yᴹ⁻¹ (y′)ˡ (y + k x y′) (#276, `_second_order_by_linear_factor`):
  * k = −1: Legendre's transformation X = y′, Y = y − x y′ with the swap and x = 1/t, y = w/t to
    an Emden–Fowler equation, its curves with their slope mapped back (`legendre.py`);
  * k N = M: first integral (y′)^(1−l) = K xᴺ yᴹ + C, solved as a homogeneous, Riccati (Bessel
    functions) or Abel equation of the table (`abel_table.py`), or separated in x (y′)^(1/(N+1));
  * l = 1, k = −1: Lambert's function of x y′/y; l = 0, N = ±1, M = −1: a linear equation for x
    (`linear_factor.py`);
  * what a point transformation makes autonomous or linear is left to the symmetries.
* One term after a change of x and y (`one_term.py`, #276, `_second_order_by_one_term`), also with
  x and y exchanged:
  * y″ = x⁻² (k y + A yᵐ): y = x^q w, q (q − 1) = k, X = x^(1−2q); with two symmetries left to these;
  * y″ = A (a x + b)ⁿ (c x + d)^(−n−m−3) yᵐ: X = (a x + b)/(c x + d), y = (c x + d) w; for odd n
    also with −X, where the curves for X are not real (`_on_curves` takes alternatives).
* Functions like exp, sinh, sin of y, or roots of y′ (`slope_variable.py`, #276,
  `_second_order_by_slope_variable`), also with x and y exchanged; a power or root of y′ is the
  new function:
  * y″ = x g(y) y′ˡ: z = ∫ g dy, P = y′^(2−l) gives P″ = K P^(−1/(2−l))/g; for sinh, cosh, sin, cos
    it is K q(z)ⁿ P^(−2n−3) with q quadratic, solved by P = √q v, dT = dz/q;
  * y″ = A xᵏ e^(ay) y′ˡ: z = e^(ay), an Emden–Fowler equation; l = 1: separable in
    u = a x y′ and t = A x^(k+1) e^(ay) (Lambert's function);
  * y″ = A x^(−1/2) e^(ay) y′ √(c y′ + d): √(c y′ + d) as a function of z; y″ = A x^(−1/2) y⁻²
    √(c y′² + d): y′ = r sinh u (cosh, sin) leads to the first form.
* y″ = (a x² + b x + c) y^(−5/3) + k y^(−1/3) (`five_thirds.py`, #276,
  `_second_order_by_five_thirds`), also with x and y exchanged, and by X = 1/L for powers of a
  linear L(x):
  * y = (dx/dt)^(3/2) gives 3/2 (x′ x‴ − x″²/2) = a x² + b x + c + k x′², differentiated
    x⁗ = 2/3 (2 a x + b + 2 k x″); the equation is one relation for its constants, t is shifted;
  * a curve for each case of the characteristic roots that the signs of a and k allow; more
    sample points for real curves (`complex_points`), as some are real for few values only.
  * (A + B x^(−2/3)) y^(−5/3): x⁗ = k x^(−5/3) is invariant under the projective transformations of
    t; x = (K/(q cosh² u))^(3/2) with q as parameter, du = c dq/(q q′), q′² a cubic, and the
    equation gives A K = −27/2 c² (one elliptic integral; also sinh, cos).

*Linear, second order*

* Linear y″ + P y′ + Q y = R (second order, first): w = y′/y gives the Riccati equation
  w′ = −w² − P w − Q;
  * its particular solution w₀, first `kernel_particular` (w free of a function K in the
    coefficients, f(x), sin(x)ⁿ, xⁿ: the coefficients of each power of K vanish on their own,
    w = −Q<sub>j</sub>/P<sub>j</sub>), else (R = 0) the ansatz, gives y₁ = exp∫w₀, reduction of order y₂ = y₁
    ∫E/y1² with E = exp(−∫P), variation of parameters for R (also with the special functions
    below);
  * without such a particular solution a left factor free of K (`kernel_left_factor`), then
    (R = 0) a new variable t (`function_variable_solutions`: g(x), ∫g dx, ∫dx/g for an
    undefined function g; log x, atan x, …, xⁿ, e^(λx), 1/x, the quotient b/c for bⁿ⁻⁴/cⁿ),
    the normal form in t constant or solved as below;
  * then the normal form u″ + I u = 0, y = exp(−∫P/2) u, I = Q − P²/4 − P′/2, matched against
    A x^(2k−2) + B x^(k−2) + C/x² (x shifted for I of degree 1 or 2) and A e^(2λx) + B
    e^(λx) + C: u in Bessel functions (B = 0) or Whittaker's M, W (Kummer's U as a Meijer G
    for 2μ an integer), z = α x^k or β e^(λx) and the Schwarzian of z in I.
* Else, two finite singular points and infinity, all regular: the exponents there (indicial
  equations) give y = (x − x₁)^r (x − x₂)^s ₂F₁(a, b; c; z), z = (x − x₁)/(x₂ − x₁) (Riemann's
  P-symbol), else, symmetric about the midpoint m (u P and Q even in u = x − m, Legendre's
  equation with equal exponents), s = (x − m)² and the same in s, √s = u;
  * else the pair at infinity, z^(−a) ₂F₁(a, a − c + 1; a − b + 1; 1/z);
  * both solutions checked at random points (deterministic, those where the series does not
    converge skipped) for the ODE and a nonzero Wronskian.
* Else, coefficients in trigonometric or hyperbolic functions of one argument u = c x (integer
  multiples of u expanded): the new independent variable t = sin u, cos u, tan u cot u, sin² u
  (sinh u, cosh u, tanh u, coth u, sinh² u, e^u, e^(2u)), each that makes the coefficients
  (g″ + P g′)/(g′)², Q/(g′)², R/(g′)² rational in t, solved as above in t until one succeeds.
* Last (R = 0): I = A + B₁ e^(lx) + B₂ e^(−lx) (A + B cos 2cx, sin, cosh) gives Mathieu's
  equation, y in `mathieuc`, `mathieus` (no numeric values in mpmath; the residual vanishes
  symbolically).

*Linear, order n > 2*

* Order n > 2: constant coefficients or Euler's equation (a<sub>k</sub> = c<sub>k</sub>/x^(n−k)): the roots of the
  characteristic (indicial) polynomial give the basis x^j e^(rx) (x^r log(x)^j)
  (`characteristic_basis`), returned directly for R = 0, else their y′/y as known solutions
  below.
* Otherwise `kernel_factor`: for a function K in the coefficients (f(x), sin(x)ⁿ) the greatest
  common right divisor M of the operators of the powers of K (zero test at random points),
  L = Q M; then Q u = R and M y = u, or the same for the adjoint (`kernel_left_factor`, Q free
  of K; order 2 too).
* Then products of 2 (order 3) or 3 (order 4) solutions of u″ + b₁u′ + b₀u = 0
  (`symmetric_power`, R = 0), and P(θ)y + xᵐQ(θ)y = r, θ = x d/dx, r a sum of powers: ₚF<sub>q</sub> at
  each root of P (`hypergeometric_solutions`; x^c exp(k x^h) where the roots are c, c + h, …;
  None where two roots differ by a multiple of m, logarithms).
* Otherwise an exponential solution y₁ = exp∫k b (b from the coefficients, k a common root of
  the residual's coefficients), y = y₁ u gives a linear equation of order n − 1 in u′,
  recursively down to order 2 (Riccati) or 1 (quadrature);
  * if the reduced equation is not solved, each further exponential solution y₂ gives the
    reduced equation's particular solution d′/d + d (d = w₂ − w, in its Riccati variable), and
    without any exponential solution a polynomial of degree ≤ 3 (`polynomial_solution`,
    coefficients from the ODE at random points) is tried as y₁.

*Nonlinear, order ≥ 2*

* Order ≥ 2 nonlinear, after Emden–Fowler: y = √w; if the ODE is linear in w = y² (y y‴ + 3 y′
  y″ = w‴/2), solved as above and returned as y² = R; else the same for x(y) (d/dx = (1/x′)
  d/dy), returned as x = R(y) or x² = R(y).
* Then exact ODEs (after the exchange x ↔ y): the numerator of the ODE as a total derivative D
  F (`first_integral`: linear in its highest derivative y^(m), G = ∫A dy^(m−1) of its
  coefficient A, the rest of lower order continues, order 0 a function of x), F = K solved by
  `integrate_ode`, K renamed C₁

### First-order ODEs with arbitrary functions of x and y

**Modules:** `function_arguments.py`, `integration.py`  
**Input:** y′ = R(x, y) with f(u(x, y))  
**Issues:** #276

* An exact equation after a factor xⁱ yʲ e^(kx + ly) (`_exact_relation`), else an argument u
  of the functions as the new variable and s = x, y, y/x or another argument: ds/du = K(s, u)
  (`_in_new_variables`) separable (`_separated`) or linear in s, log s, a power or an
  exponential of s (`_linear_in`).
* The parts are values of K at fixed s or u, the form is tested at random points
  (`kernel_factors._vanishes`).
* Runs before `exact_solution`, only for equations with arbitrary functions

### First-order ODEs with arbitrary functions of y′

**Modules:** `contact_curves.py`, `integration.py`  
**Input:** E(x, y, y′) = 0 with f(u(x, y, y′))  
**Issues:** #276

* Two functions s, t of x, y, p = y′, arguments of the arbitrary functions, as coordinates on
  E = 0 (`_surface`);
  * on a solution dy = p dx, thus ds/dt = K(s, t), solved by the forms of `function_arguments`
    (`_along`), or t = C₁;
  * where ∫ds/A(s) = ∫B(t) dt + C₁ is not solved for s, a `ParametricSolution` with both
    parameters and this `relation`.
* s and t both constant on the solutions (contact bracket 0, `_in_involution`): F(s, t) = 0
  with s = C₁ and y′ eliminated.
* (y′)² ± y² by the first integrals of y″ ± y = 0 (`_framed`), sqrt((y′)² + 1) by polar
  coordinates (`_polar`).
* `_surface` checks the coordinates on E = 0 at random points.
* Runs first in `integrate_ode`, only for these equations

### Second-order ODEs F(u, v, …) = 0, arguments constant on the solutions

**Modules:** `constant_arguments.py`, `integration.py`  
**Input:** y, y′, y″ in arbitrary functions  
**Issues:** #276

* y‴ from du/dx = 0 for an argument u; d/dx of the ODE vanishes there (`_constant_on`).
* Three arguments: y′, y″ eliminated from u = C₁, v = C₂ (`_eliminated`);
  * else three-parameter curves (`_families`) from y‴ = …, from u = C₁, or from y″
    eliminated between u and v, by `integrate_ode`;
  * the ODE on them is the relation between the constants (`_on_curves`), solved for a
    constant or put into the solution (`_solved`).
* First choice: without integrals and I

### Second-order ODEs with arbitrary functions by two quadratures

**Modules:** `reduced_curves.py`, `integration.py`  
**Input:** E(x, y, y′, y″) = 0  
**Issues:** #276

* Coordinates s(x, y), z(x, y, y′) with dz/ds = K(s, z) (`_in_pair`), from the arguments,
  bases of powers, y′ with a factor (`_absorbing`) and (du/dx)²/(c u<sub>y</sub>) for a term c f(u)
  (`_squares`, the autonomous case);
  * z(s) or s(z) by `contact_curves._along` (`_first`), then x or y along the solution
    (`_second`; both roots where z is quadratic in y′, `_slopes`).
* An ODE not solved for y″ gives E(s, z, dz/ds) = 0, solved by `contact_solution`
  (`_implicit`).
* Integrals stand as functions of their limit while the form of K is tested (`_integrated`).
* In positive symbols √(-C1 - s²) would be imaginary: C1 with the sign for which a root is real
  (`_real_roots`), and (-1)^(2m) = 1 (`_even_powers`).
* Not solved where only a relation between s and z is found

### Second-order ODEs with known functions

**Modules:** `named_functions.py`, `integration.py` (`_by_named_functions`)  
**Input:** y″ = K(x, y, y′) without arbitrary functions  
**Issues:** #276

* `with_arbitrary`: the factors of each term of K in one variable, functions and powers of one
  argument, become arbitrary functions (first without, then with the rational powers of a
  variable);
  * `_transformed` solves that ODE, `with_known` puts the known functions back (integrals of
    powers and exponentials by a rule); else `reduced_solution` on the ODE itself.
* Before the λ-symmetries and the symmetry search (`_by_integrals`), except for ODEs with rational
  powers only (`_rational_powers`): there after the search, if it fails

### The first-order equation that remains of these

**Modules:** `remaining_equations.py`, `integration.py` (`_remaining`)  
**Input:** the same, not linear, `partial=True`  
**Issues:** #276

* After `_transformed` (all methods without symmetries) and before the symmetries:
  `exact_integral` (F(x, y, y′) = C₁, factors m(y), x m(y)), else `remaining_equation`: the
  pairs s, z of `reduced_curves` and some more (`_pairs`), each tested numerically first
  (`_is_function_of`: the Jacobian determinant of dz/ds, s, z vanishes, arbitrary functions
  replaced by polynomials in `_concrete`), only then expressed in s and z (`_expressed`) and
  checked numerically again;
  * result a `PartialSolution` with `variable` s

### Second-order ODEs quadratic in y′: λ-symmetries

**Modules:** `lambda_symmetries.py`, `integration.py` (`_lambda_reduced`, `_by_lambda_symmetry`)  
**Input:** y″ = b₂ y′² + b₁ y′ + b₀, bᵢ(x, y), not linear  
**Literature:** Muriel, Romero (2009); Orhan (2026)  
**Issues:** #155

* ∂<sub>y</sub> with λ = b₂ y′ + b; S₁ = b₁<sub>y</sub> − 2 b₂<sub>x</sub>, all conditions tested numerically
  (`_vanishes`);
* S₁ ≠ 0 (`lambda_reduction`): b is a quotient of derivatives of the bᵢ, no search; w = m y′ − G
  with w′ = h(x) w + k(x), so r w − ∫ r k dx = C₁, of first order for y;
* the same for x(y) (`quadratic_integrals.x_of_y`): ODEs cubic in y′;
* S₁ = 0 (`linear_in`): u = ∫ m dy, m = exp(−∫ b₂ dy), linear equation for u(x);
* last of the methods without symmetries (`_by_integrals` in `_transformed`): the linear equation by `_linear`, that of
  first order by the direct methods and inherited symmetries only (a full search takes long);
* `partial=True`: the equation as a `PartialSolution`; with arbitrary functions after `_remaining`

### Second-order ODEs with a quadratic first integral

**Modules:** `quadratic_integrals.py`, `integration.py` (`_by_quadratic_integral`)  
**Input:** as before, or the same for x(y)  
**Issues:** #155

* I = A y′² + B y′ + C constant: linear PDEs for A, B, C(x, y), their `JanetBasis` (limit 5 s); rank 2
  (I and 1) → B/A, A<sub>x</sub>/A from the basis; other ranks belong to `lambda_symmetries.py` and
  `by_derivative.py`; only with coefficients in the rational function field (`_in_field`);
* `autonomous`: u = g(x) ∫ m dy + s(x), dt = g/√a dx, I = u<sub>t</sub>² + V(u), so
  ∫ du/√(C₁ − V) = ±t + C₂, two solutions; not evaluated where SymPy gives a hypergeometric function;
* before the λ-symmetries (`_by_integrals`), but the energy of an autonomous ODE only after the symmetries fail
  (`energy=True`, `_by_energy`): d/dx gives shorter solutions

### Nonlinear ODEs of order ≥ 3 by one order less

**Modules:** `order_reductions.py`, `lower_equations.py` (`_lowered`), `integration.py`
(`_by_lower_order`)  
**Input:** E(x, y, …, y^(n)) = 0, not linear  
**Issues:** #276

* `reductions`: linear u = q (y′ − k y), k from the bases of powers and arguments, 0 or m/x,
  where E depends on y through u only;
  * scalings x → c x or x → x + log c with y → cᵏ y, k from the weights of the terms at
    x = y = … = 1 (`_weight`; a single term F(…) must be invariant itself), checked at random points, u(v) with v = y x^(−k) or y e^(−kx)
    (u = y′, v = y for k = 0), the derivatives by the recursion P′ = (k − j) P + v (u − k)
    dP/dv;
  * the same scalings in x − x₀ and w = y + g(x) (`_shifted_reductions`): g from an argument or
    base c (y + g(x)) if x is gone afterwards, x₀ and a constant g also from the common zero of
    two linear functions a x + b y + c;
  * q ∂<sub>x</sub> + ((n − 1)/2 q′ + k) y ∂<sub>y</sub> with a quadratic q(x) (`_projective_reductions`):
    q a base of degree 2 or a product of two of degree 1, k from an argument c y/h(x) or the
    exponents in y^(n) = c(x) yᵐ; v = y/h, u = q v′; only if x is gone afterwards;
  * the scalings for w = exp(y), so y → y + k log c (`_logarithmic_reductions`), and for
    w = xᵐ y as in x y‴ + 3 y″ = f(x y) (`_product_reductions`);
  * last, all of them again with λ x + m log y as the logarithm of one product exp(λ x) yᵐ
    (`_one_logarithm`), also for terms a log x + b log y of the equation.
* `_no_weight`: whether there is a weight k at all is tested first at random points (rank of
  three rows), as `cancel` takes long on equations with many parameters.
* The lower equation by the methods without symmetries, then `solution_back` with one
  quadrature; before the symmetry search.
* With `partial=True` the first reduction as `PartialSolution`; before it the methods without
  symmetries, exact ODEs also without a symmetry search for their first integral
  (`_transformed(search=False)`, as in `_directly_solved`).
* A derivative of symbolic order: `NotImplementedError` at the start of `integrate_ode`.
* y′ is taken as positive

### Nonlinear ODEs in G(d/dx) y

**Modules:** `operator_reductions.py`, `lower_equations.py` (`_by_operators`), `integration.py`
(`_by_linear_operator`)  
**Input:** order n ≥ 3, not linear, y only through u = G(D) y, constant coefficients  
**Issues:** #276

* G: the characteristic polynomial of an argument or base linear in y, y′, …, or the gcd of two;
  highest degree first; y^(m) = u − …, y^(m+1), … inserted, y, …, y^(m−1) must be gone.
* The equation of order n − deg G for u without symmetries, then the linear G(D) y = u(x).
* `_lowered` takes deg G ≥ 2 before, deg G = 1 after the reductions by one order.

### First integrals of nonlinear ODEs of order ≥ 3

**Modules:** `first_integrals.py`, `lower_equations.py` (`_integral_chain`), `integration.py`
(`_by_integrating_factors`)  
**Input:** E(x, y, …, y^(n)) = 0, not linear  
**Issues:** #276

* `first_integrals`: for monomials m(y, y′, …), 1/h(y^(n−1)) and 1/A² for a sum A(x, y) as
  the coefficient of y^(n) (`_factors_of`) Euler's operator on h(x) m E is Σ h^(j) c<sub>j</sub>;
  * a rank test of the c<sub>j</sub> at random points (mpmath, SVD) tells whether h ≠ 0 exists, h from
    the coefficient of least order (h = 1, exp∫k, constant coefficients or Euler's type), F by
    integration in y^(n−1), …, x, D F = μ E checked at random points.
* `_integral_chain` repeats this with F = C₁, …; a second first integral is freed of y^(n−1)
  by the first (`eliminated`); it stops at a linear equation.
* The equations left are tried without symmetries, lowest order first, unevaluated integrals
  as arbitrary functions of x (`named_integrals`); before the symmetry search, after
  `order_reductions`; with `partial=True` the last one as `PartialSolution` if there are two
  or more or no reduction.

### Nonlinear ODEs by linear ones

**Modules:** `by_linear.py`, `integration.py` (`_by_power`, `_by_schwarzian`)  
**Input:** order ≥ 3 linear in yᵏ; 2 y′ y‴ − 3 (y″)² = R  
**Issues:** #276

* `linear_in_power`: k from the coefficients of y^(n) and y′ y^(n−1), the linear equation from
  its values at w = 1, checked at random points.
* `schwarzian_form`: R = f(x) (y′)² + g(y) (y′)⁴: u″ + f u/4 = 0, w″ = g w/4, w₁(y)/w₂(y) a linear
  fractional function of u₁/u₂; R = f(x) (y′)² + g(x) (y′)^(5/2)/y: v = y/√y′ solves v″ + f
  v/4 = −g/4, y = 1/(C₃ − ∫dx/v²); R = f(y) (y′)⁴ + g(y) (y′)^(7/2)/x the same for x(y).
* The linear equations by `_linear`, in `_transformed`; ∫dx/v² stays unevaluated unless v is
  rational.
* `partial=True`: the linear equations (`PartialSolution.second` for the one in y).
* One root of (y′)^(5/2): the solution holds where y v > 0

### Nonlinear ODEs with a linear derivative

**Modules:** `by_derivative.py`, `integration.py` (`_by_derivative`)  
**Input:** order ≥ 2, of second degree in y, y′, …, y^(n)  
**Issues:** #276

* `linear_derivative`: D E + λ E = A L with A = ∂E/∂y^(n), λ a function of x and L linear of
  order n + 1: 2 y y″ − (y′)² + f(x) y² + a gives y‴ + f y′ + f′ y/2. λ from the remainder of
  the division by A.
* `derivative_solution`: L = 0 by `_linear`; `_promising` skips order 4 with arbitrary functions
  and symbolic powers of functions, where the search does not end.
* `relation`: on these solutions the ODE is one relation of second degree between the n + 1
  constants, evaluated at x = 0 where all is regular, else with Bessel functions and integrals as
  symbols (`_as_symbols`, the Wronskian of J and Y eliminates Y′).
* `without_one`: the relation solved for a constant in which it is linear.
* `partial=True`: the linear equation as `PartialSolution`, no substitution.

### Point transformations

**Modules:** `canonical_forms.py`, `integration.py`  
**Input:** ODE of any order, (sigma, rho)  
**Issues:** #192

`transform_ode`: v^(n) by total derivatives (`_highest_derivative`, first order directly), x
and y solved from u = sigma, v = rho (`_transform_ode`, also used by the canonical forms);
`back_transform`: relations by substitution and `_explicit`, curves by `_through`

### lie_solve

**Modules:** `integration.py`, `canonical_forms.py`  
**Input:** 2nd/3rd order ODE  
**Issues:** #14

Canonical form of the symmetry class solved, back by `back_transform`; `integrate_ode` uses it
for groups that are not solvable or when the generators fail

### Invariants, canonical coordinates

**Modules:** `invariants.py`  
**Input:** one generator  
**Issues:** #42

Characteristic system by quadratures, else `dsolve` (fast hints); parameter z<sub>k</sub> preferably one
whose xi depends on z<sub>k</sub> alone, parameters aside

### Similarity reduction

**Modules:** `reduction.py`  
**Input:** PDE + generator  
**Issues:** #15

Invariants as new variables

### Optimal systems

**Modules:** `optimal_systems.py`  
**Input:** Lie algebra  
**Issues:** #44, experimental

Adjoint action, numeric equivalence search

### Group classification

**Modules:** `classification.py`  
**Input:** system with parameters  
**Issues:** #16

Janet bases split into disjoint parameter cases

### Thomas decomposition

**Modules:** `thomas.py`  
**Input:** polynomial system  
**Issues:** #58

Split into simple systems (algebraic stage): `_decompose` runs `_step` depth first on
immutable `_System`s; `normal_form=False` skips the Groebner normal form

### Differential Thomas decomposition

**Modules:** `differential_thomas.py`, `thomas.py`  
**Input:** polynomial PDEs, inequations, functions  
**Issues:** #58 stage 3

* rankings orderly, elimination or blocks; coefficients reduced modulo lower equations only
  where that shrinks the polynomial (`reduce_coefficients`);
  * factors and resultants by python-flint, generators by index (SymPy's lookup by object
    dominated);
  * `_DifferentialRing(_Ring)`: jets up to an order bound (raised on `_OrderBoundError`),
    total derivatives, Janet division from the last derivation;
  * overrides the hooks `reductor` (Algorithm 3.3), `insert_equation` (3.2: requeues entries
    in the new cone, queues non-reductive prolongations once, `_System.prolonged`) and
    `is_coefficient` (independent variables are the coefficient field);
  * the algebraic `_decompose` unchanged

### Linear differential operators

**Modules:** `linear_operators.py`  
**Input:** coefficients rational in x  
**Issues:** #23

* `LinearOperator`: composition by Leibniz, right division, `gcrd` and `lclm` by the
  (extended) Euclidean algorithm;
  * `rational_solutions`: poles at the roots of the leading coefficient (after
    `polynomial_coefficients`), orders and degree from the indicial equations (`_pole_order`,
    `_degree_bound`), coefficients by `linsolve` (Schwarz Alg. 2.1);
  * `right_factors` (Alg. 2.2, any order): principal parts and exponents of the solutions at
    each pole and at infinity (`_local_solutions`: Newton polygon, `twisted`), poles with one
    class of exponents or of degree > 2 jointly over the roots of the irreducible factor
    (`_conjugate`), per combination the polynomial solutions of the twisted operator;
  * `loewy` (orders 1 to 3): the lclm of all irreducible right factors, then the quotient;
    order 2 factors of order 3 from the right factors of the `adjoint`.
* Used by `ode_classes.linear_solution` for coefficients rational in x

### Hyperexponential integrals

**Modules:** `hyperexponential.py`  
**Input:** f with f′/f rational  
**Issues:** #276

* `hyperexponential_integral`: int f = G f, G rational with G′ + (f′/f) G = 1: its poles where
  f′/f has positive integer residues (`_denominator`, modulo the irreducible factors), its
  numerator by `linsolve`; without such a G no full `integrate` for symbolic powers.
* `rational_integral`: symbolic quadratic denominators by log and atan.
* Used by `quadratures._quadrature` and `ode_classes._exp_integral`, before SymPy's
  `integrate`

### Partial results of linear ODEs

**Modules:** `partial_solutions.py`, `integration.py`  
**Input:** linear ODE of order ≥ 3  
**Issues:** #276

* `partial_solution`: known solutions (constant coefficients, `circular_solutions` (sinh,
  cosh, sin, cos u, x times these, numerically), `kernel_factor`, polynomial, exponential,
  right factors), M monic of least order vanishing on them, L = Q∘M; `PartialSolution`: the
  solutions, Q u = R, u = M y.
* `integrate_ode(partial=True)` returns it before any other search if order Q ≥ 2.
* No y known: `integrated`, solutions z of the adjoint (1, x numerically; `kernel_factor`,
  exponential) lower the order, M y = u with constants in u; `_linear` uses it for the general
  solution when order M = 1

### Linearization of ODEs

**Modules:** `linearization.py`  
**Input:** ODE linear in its highest derivative  
**Issues:** #47

* `is_linearizable`: dimension and derived algebra (Lyakhov et al., Test I);
  * `linearizing_system`: the conditions on phi, psi and the Laguerre-Forsyth coefficients,
    split by `differential_thomas_decomposition` (Test II); arbitrary functions as a lower
    block of the ranking;
  * `generators_by_linearization`: all 8 generators of y″ = F from a commuting pair X₂ = rho
    X₁ among the found ones (t = rho, X₁(u) = 1, u″ = f(t)), called by
    `LieSymmetries.generators` when fewer than 8 are found

### Branches of an ODE

**Modules:** `symmetries.py`, `differential_thomas.py`  
**Input:** ODE polynomial in its derivatives  
**Issues:** #72

`branch_symmetries`: differential Thomas decomposition; `Branch` kind (ode, lower order,
parameters), one equation in y each, symmetries of the ode and lower order branches

### Scaling symmetries

**Modules:** `scaling.py`  
**Input:** equation  
**Issues:** #48

Linear algebra on exponents, no Janet basis

## Corner cases and fallbacks

Most corner-case code sits in three places: equation preprocessing and the
expression-level fallback in `infinitesimals.py`, the solver's preprocessing and ansatz in
`solve.py`, and the field extensions in `coefficients.py`. Each entry names the input that
needs it; many cite the catalogue entry or issue that forced it.

### Determining equations (`infinitesimals.py`)

* `determining_condition` + `split_jet_coefficients`: Fallback when the ring route returns
  None: infinitesimals or numerator with `Derivative`, `Subs` or arbitrary functions, or not
  polynomial in the jet coordinates
* `_on_lower_derivative`: Equation not solvable for its highest derivative but linear in a
  lower one: u<sub>t</sub> + F(u<sub>xx</sub>) = 0 (#84), not y″ for y‴
* `_algebraic_in_highest_derivative`: One square root of the highest derivative: Kamke 1.558
  (#5)
* `_power_generators`: Powers of jet variables with symbolic exponent: Kamke 6.57, y″ = a (x
  y′ - y)^r
* `_algebraic_generators`, `_power_remainder`, `helpers.grouped_coefficients` (also the
  solver's `_identity_coefficients`): Rational exponents of jet variables, with relations
  G^q - b = 0; the pseudo-remainder by such a relation and the coefficients by the jet
  monomials term by term, not by Poly over a large domain
* `_function_generators`, `_exp_generators`: log, atan, exp and arbitrary functions F(p) of
  jet variables as new generators
* `_real_and_imaginary_parts`: I from trigonometric functions written as exponentials (real
  infinitesimals)
* `_local_signs`: `Abs` and `sign`: constant sign locally
* `_exact_numbers`: Floats in the equation, as rationals
* `_lambert_w_rewritten` (`determining.py`): LambertW identities: Kamke 1.565 (#77)
* `_ode_system_reduction`, `_check_termination`: Systems of ODEs: substitution of leading
  derivatives must terminate (orderly ranking, every derivative in a value below its
  leader, #176)
* `janet_basis_from_ode`, `is_janet_basis_of_ode` (`determining.py`), `_linear_system_ode`: A
  single ODE as a system of one equation: wrappers of the `_odes` functions; y(x) becomes the
  symbol y (#66)
* `simplified_residue`, `_symbolic_powers` (`determining.py`): Verification where `simplify`
  misses identities in symbolic powers (powers of a base whose exponents differ by a number,
  also over a common denominator, #184) or trigonometric functions (`expand_trig`)
* `_substitution` (`determining.py`): `verify_symmetries`: each derivative of a generator's
  components computed once for all determining equations, `subs` only as fallback
  (Kadomtsev-Pogutse, 632 equations)

### Coefficient field (`coefficients.py`, `janet_basis.py`)

* `_UnsupportedError` + `Coeff` expression mode: Atoms the field cannot represent: the
  coefficient stays a SymPy expression
* `_trigonometric_normal`, `_FieldState._relations`, `drop_generators`: sin/cos, sinh/cosh
  with cos^2 + sin^2 = 1; finer trigonometric base
* `_is_root_base`, `_root_normal`, `_FieldState.root`: One square root of a squarefree
  polynomial (sqrt(x^2 + y^2 + z^2), hydrogen atom; EqWorld ODE 3.11) as a generator s, every
  element kept linear in s with a denominator free of s (#176)
* `_exponents_in_partial_fractions`: Exponents that are fractions of parameters: x^(l/(l + 2))
* `_cancel`: x^(n - 1) and x^(-2n) as powers of x and x^n, or a zero is not recognized (PZ
  3.2.4.173)
* `_derivative_of_compound`: d/dx f(y/x): arbitrary functions of non-symbol arguments
* `_field_mul`: Huge numerators via python-flint (EqWorld 3.32); cross gcds first, no cancel
  of the product
* `nonzero_factors`, `split_assumptions`, `parameter_conditions`, `singular_loci`: Divisions
  by factors that may vanish: parameter cases excluded, loci where the basis fails

### Solver (`solve.py`)

* `ansatz`, `ansatz_generators`, `candidate_functions`: Last step when the integration steps
  stall: monomials up to a degree, then log, sqrt, exp, sin/cos families (for an infinite
  algebra only those the system points to); `linearly_independent` keeps the solutions
  independent over the constants, by one random combination of the components at each random
  point
* `_characteristic_exponentials`: Constant-coefficient equations in several variables:
  exp(x + t) for F<sub>tt</sub> = F<sub>xx</sub>
* `_common_powers`, `_common_exponentials`: Symbolic exponents that SymPy merges: B^2 B^(c/a),
  exp(a x)
* `_sines`: sin(n t), cos(n t) expanded so sin and cos split independently
* `_powers_of_logs`: dsolve's exp(a log y) back to y^a
* `_split_free`, `_divides_unevenly`: Splitting by coordinates free of the unknowns; poles at
  v = 0
* `_from_constants`: No equations left: one generator per constant
* `_substituted`, `_linear_matrix`, `_nullspace`: The ansatz: its components' derivatives
  computed once per derivative; the condition matrix in one pass over the terms; the null
  space by exact row reduction (`DomainMatrix` over QQ or the rational functions in the
  parameters)
* `symengine_backend.in_symengine`, `symengine_backend.substituted`: With the optional
  `symengine` (extra `fast`, module `symengine_backend.py`): substitution, differentiation,
  expansion and the numerator of the ansatz conditions in SymEngine, converted once each way
  (None where a result does not convert back, e.g. Derivative(f(y/x), y/x)); Dummy symbols
  mapped to plain ones and back; `DELIERIUM_SYMENGINE=0` turns it off. Not used for the
  determining equations: SymEngine merges (a+u)^(1/3) into the denominator's powers, a form
  the later steps handle more slowly
* `commutators`: Called by `LieSymmetries.generators` for a finite algebra with an incomplete
  solution (then `generators_by_linearization` for dimension 8; with `linearize=True` also
  `canonical_form`'s transformation to v″ = 0 and `sl3_back`, slow: SymPy's `solve_riccati`
  in `_reduced_solutions`, #175): commutators of the found generators that are independent of
  them (Kamke 6.134, 6.184, 6.210)

### Lie algebra and applications

In `lie_algebra.py`:

* `_RationalAtPoints`, `_exponentials_as_powers`, `_values_at_points`, `_parameter_symbols`,
  `_exp_form`: Transcendental coefficients: evaluation at random points instead of exact
  algebra; roots and functions of parameters alone stay symbols (p = s^d keeps
  sqrt(p)^2 = p); hyperbolic functions written by exp in the span check (#202)
* `_jets_at_point`, `_vanishes_or_pole`: Base point where a coefficient has a pole or an
  assumed factor vanishes: sin(4 pi x) at integers; the candidate points (`_small_points`) are
  generated lazily, 8^9 do not fit in memory; `_vanishes_or_pole` first at random values of
  the remaining function values and parameters (nonzero there: no cancel)

In `quadratures.py`, `ode_basics.py` and `generator_reduction.py` (parts of `integration.py`):

* `_quadrature`, `ode_classes._simplified` (integrals kept: evaluated they may differ by a
  constant), `_direct_integral`, `_attempts`, `antiderivatives.differentiates_to`, `_generic`, `_absorbed`;
  `hyperexponential.hard_denominator`: Integrals that `integrate` cannot finish (also those of
  Bessel and hypergeometric functions: its parts rule may not end); wrong antiderivatives
  (depending on SymPy's cache), rejected by `antiderivatives.differentiates_to` at a random point (SymPy
  floats: no underflow to 0 = 0); Piecewise from special parameter values; constants in
  exponents
* `_agrees`, `_root`: Identity tests at random points instead of `simplify`
* `kernel_factors.not_linear` (in `_linear_form`): linearity tested at random points before the
  ODE is solved for its highest derivative; the time of SymPy's `factor` there depends on chance
  (PZ 2.9.3.19–21: 1 s or over 900 s)

In `invariants.py`:

* `_quadrature` (separable and linear characteristic equations before `dsolve`, #130),
  `_solutions` (whitelist of `dsolve` hints, matched alone by `helpers.matching_hints`, not by
  `classify_ode`'s every solver), `_is_zero`, `_without_abs`, `_cases`, `_local`: dsolve hints
  that never end; branches and regions (asinh(x/sqrt(t^2 - x^2)) for t > x); Piecewise; Abs

In `riccati.py`:

* `_partial_fractions`, `_constant_of`: Riccati solutions SymPy misses (residues with
  parameters); special constants C = oo, 0

In `canonical_forms.py`:

* `_s31_j37`, `_s34_j37`, alternatives in `_s31`, `_s33`, `_s34`, `_tidy`: Janet types J<sub>3,7</sub> vs
  J<sub>3,6</sub>; corrected formulas where Schwarz's book has errata; local simplification

The split is not always by function: `JanetBasis` itself carries assumption bookkeeping
(`LHDP._assume`) on every division, which only matters for equations with parameters or
singular coefficients.

## Infrastructure

- **`helpers.py`**: `func_diff` (derivative by a function), `finish_substitution`,
  `make_infinitesimal`, `plain_symbol`, printing in Lie's notation (`ltf`, `lie_form`),
  and the shared numeric checks `random_point`, `numeric_value`,
  `numerically_zero` (the one tolerance, `NUMERIC_TOLERANCE`, of all numeric zero tests),
  `commensurable_families`, `generic_case`; `PriorityQueue` (lowest key first, ties by
  arrival) for the incremental Janet basis.
- **`lists.py`** (#231): the Wolfram Language list functions without a counterpart in
  `itertools`, `more-itertools` or the builtins (`rotate_left`, `pad_left`, `differences`,
  `positions`, `contains_only`, ...). List handling elsewhere uses these and
  `more-itertools` (`map_reduce`, `unique_everseen`, `first`, `argmin`) instead of
  hand-written loops.
- **`derivative_operators.py`**: Euler operator, variational and Fréchet derivatives and
  the adjoint; used for variational problems, not on the symmetry path.
- **`visualization.py`**: generator LaTeX, vector-field and flow plots in 2 or 3
  coordinates (3D: `mplot3d` quiver plus streamlines integrated by `rk4`), several
  projections per generator for more coordinates (`vector_fields(projections=...)`),
  the Janet staircase.
- **Tests**: `tests/symmetry_catalog.py` holds the catalogue (1355 entries: Kamke,
  Schwarz, Bluman–Anco, Hydon, EqWorld, CRC, MDPI papers and others), each with its
  dimension and generators. Equations are SymPy strings with `D` for `Derivative`,
  e.g. `D(u(x, t), (x, 2))`. Catalogue-wide checks are marked `slow` and deselected by
  default.
- **Benchmarks** (`benchmarks/`): cross-checks against BLAD, CoCoA, GAP, MathLie, DIMSYM
  and others; results in [BENCHMARK.md](BENCHMARK.md).
