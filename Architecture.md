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

| Step | Module | Main functions | What it does |
| --- | --- | --- | --- |
| Determining equations, ODE/PDE | `infinitesimals.py` | `determining_system`, `overdetermined_system_ode/odes/pde/pdes`, `_ring_determining_equations`, `_JetSpace`, `_jet_coefficients` | Prolongation pr X in one sparse polynomial ring of jet coordinates, only the components eta_J of the derivatives in the equation (and those they are computed from); on N = 0 by substitution or pseudo-remainder in the highest derivative; coefficients by jet monomials |
| Prolongation (symbolic) | `infinitesimals.py` | `prolongation`, `prolonged_infinitesimals`, `_prolonged_cached` | Extended infinitesimals eta^(k) by total derivatives, cached per variables, infinitesimals and order (not per equation); used for systems of ODEs and PDEs (`system_reduction.py`, `_pde_system_reduction`: one leader per equation, of distinct dependent variables, its derivatives replaced; the choices of leaders are tried, highest first, until one admits an orderly ranking in which every derivative in a value, not only the reducible ones, is below its leader (termination, #176); no integrability conditions) and as the expression-level route |
| Janet basis | `janet_basis.py`, `lhdp.py`, `involutive.py` | `JanetBasis`, `_completion` / `_completion_step`, `complete_system` (Algorithm C1), `integrability_conditions_by_function`, `minimize`; in `lhdp.py`: `Dterm`, `LHDP`, `reorder`, `reduce_by_system`, `autoreduce`; in `involutive.py`: `involutive_completion` | Completion of the linear homogeneous system: `_completion` first runs Gerdt–Blinkov's incremental completion (`involutive.py`, `_InvolutiveCompletion`, #199): equations and prolongations by nonmultipliers in a `PriorityQueue`, lowest leading derivative first, reduced involutively (`_involutive_reduce`), tails reduced on insertion, criterion C2 as a heuristic; if its coefficients grow past `GB_GROWTH_TERMS` it gives up. Then `_completion_step` (autoreduce, complete, integrability conditions over nonmultipliers) on immutable states, which confirms the result (one pass, except in 5 catalogue systems), then the minimal reduced basis. `lhdp.py` holds the terms and differential polynomials, reduction and autoreduction; `janet_basis.py` re-exports them. `_autoreduce` keeps, per equation, the leading derivatives known not to reduce it (`_Irreducible`, #176), and skips the head an unchanged pass already reduced by (`skip` of `_reduce_by_system`). If a reduction makes the coefficients grow (`_check_growth`), `_autoreduce` starts again smallest equation first (`_autoreduce_smallest_first`), except with arbitrary functions in the coefficients (`Context.arbitrary_functions`) (#139). Optional limits (`timeout`, `max_order`) and a `progress` callback: `_Limits` on `Context.limits`, checked after every reduction and every pass, `LimitExceededError` carries the `Progress` |
| Janet division | `multipliers.py` | multipliers, Janet classes, minimal completion, `JanetTree` | Multiplier/nonmultiplier variables of the leading derivatives (exponent vectors); `JanetTree` (#161) gives all multipliers in one walk and the Janet divisor along one path |
| Ranking | `matrix_order.py` | `Mgrevlex`, `Context` | Term order of derivatives as a weight matrix |
| Coefficient arithmetic | `coefficients.py` | `Coeff`, `fresh_field`, `primitive`, `cofactors` | Coefficients as elements of one rational function field (python-flint gcd); exact zero test |
| Dimension and type | `janet_basis.py` | `JanetBasis.rank`, `type`, `janet_type`, `parametric_derivatives` | Dimension = number of parametric derivatives; Schwarz's Janet type J(r)_{n,k} |
| Lie algebra | `lie_algebra.py`, `lie_algebra_types.py` | `LieAlgebra.from_janet_basis`, `VectorField`, `_normal_forms`, `_jets_at_point` | Structure constants from jets of the generic solution at a point; type in Lie's classification up to dimension 4 |
| Generators | `solve.py` | `solve_determining_equations`, `default_steps`, `run_steps`, `SolverState` | Step chain: `integrate_one_term`, `solve_linear_ode`, `solve_euler_ode`, `solve_algebraic`, `integrate_known`, final `ansatz`; each generator checked by `_satisfies` |
| Front door | `symmetries.py` | `LieSymmetries`, `lie_symmetries` | Lazy combination of the steps; `verify_symmetries` checks a generator against the equation |

Built on the main path, each a main algorithm of its own:

| Application | Module | Input | Method |
| --- | --- | --- | --- |
| Symmetry class (#12) | `symmetry_classes.py` | Janet basis, Lie algebra | Schwarz Thms 5.8–5.17 by invariants of the algebra and 1-jets |
| Canonical form (#13) | `canonical_forms.py`, `riccati.py` | Janet basis coefficients | Schwarz Thms 6.7–6.33: sigma, rho from coefficient systems |
| Integration, order reduction (#43, #14) | `integration.py` | generators | Reduction level by level by the algebra's structure, quadratures; `ParametricSolution` x(p), y(p) where a first integral is not solved for the derivative. When that fails, `_integration` runs again with `_Integration(anew=True)`: a reduced ODE without inherited symmetries is integrated on its own (`_anew`, Hydon 6.2: hidden symmetries), its symmetries limited by `_ANEW_TIMEOUT`; first order by translation, class and inherited symmetries. `_branches` skips `solve` on relations with the derivative in an inverse trig function and in log or exp (Lambert W) |
| Inherited symmetries of first-order ODEs (#158) | `first_order.py` | first-order ODE or system | `inherited_symmetries`: generators of the differentiated equations, the constant combinations the first-order ones admit (null space at random points, `_RationalAtPoints`, checked exactly), closed under brackets up to a limit; `integrate_ode` tries them first (Janet basis timeout 10 s) |
| ODE classes by transformations (#218) | `ode_classes.py`, `kernel_factors.py`, `abel_table.py`, `integration.py` | first-order ODE | Riccati y' = P y² + Q y + R: particular solution k b, else -Q/P - k b, from an ansatz (terms of the coefficients), then y = y0 + 1/v, two quadratures. Abel equations of the first kind y' = f3 y³ + … and second kind (y + g) y' = f2 y² + f1 y + f0: linear changes of y and x to the canonical forms z' = z³ + Φ(ξ), w w' − w = Φ(ξ); solved when Φ is constant (separable) or, second kind, linear in ξ (homogeneous); the tests need no quadrature. Otherwise, second kind z z′ = F1 z + c, c constant: u = z − G, G = ∫F1, gives dx/du = (u + G(x))/c, and for G = c1 e^(kx) + c0 + c₋₁ e^(−kx) (also cosh, sin) v = e^(kx) solves a Riccati equation in u, linearized to U″ − Q U′ + P R U = 0 and solved as below (Hermite type). Then, second kind with ξ(x) invertible: Φ(ξ), also Φ(ξ − β) for the free constant of ξ (β from the bases p ξ + q of fractional powers), is matched against the handbook's table of solvable canonical forms (`abel_table.TABLE`, 1.3.1-2: 41 entries, parametric curves in Bessel functions, elliptic and other integrals, signs ± as a symbol s; misprints corrected by fitting A along the curves) — a shape filter (kinds of t-terms, growth for large t) before solving for the entry's parameters (coefficients of t-factors by elimination, `match`, values at points for unknowns inside roots); the first mapped-back curve that satisfies the ODE is returned. First kind without a constant invariant: a particular solution r = k b (b from the coefficients, k a common root of the residual) and y = r + 1/w give the second kind w w′ = −G1 w² − G2 w − f3, solved as above. Last, y' = M/N with an integrating factor μ(z) of M dx − N dy, z one of x, y, x ∓ y, x² ∓ y², x y, y/x ((P_y − Q_x)/(Q z_x − P z_y) a function of z): the potential F = C1, integrated in z at fixed y (x = u + y, …: exp(a/(x − y)) only integrates in u), else in x. Then, M and N polynomials of degree ≤ 3: x as a function of t = y or of an invariant line t = y − k x − c (M − k N vanishes on it; k, c by `solve`), solved the same way once (Riccati, Abel, integrating factor), t = L(x, y) put back. `integrate_ode` tries these before the inherited symmetries (the symmetry search of a Riccati equation is slow). Generalized Emden–Fowler y'' = A xⁿ yᵐ y'ˡ (second order, before the symmetry search): breadth-first search over the swap x ↔ y, x = 1/t with y = w/t (l = 0) and the Bäcklund transformation of order 3 to an autonomous or y-free image, solved by `integrate_ode`, its solutions mapped back as `ParametricSolution` curves; a curve is kept if it satisfies the ODE at two of twenty random points (fractional powers hold on one branch). Linear y'' + P y' + Q y = R (second order, first): w = y'/y gives the Riccati equation w' = −w² − P w − Q; its particular solution w0, first `kernel_particular` (w free of a function K in the coefficients, f(x), sin(x)ⁿ, xⁿ: the coefficients of each power of K vanish on their own, w = −Q_j/P_j), else (R = 0) the ansatz, gives y1 = exp∫w0, reduction of order y2 = y1 ∫E/y1² with E = exp(−∫P), variation of parameters for R (also with the special functions below); without such a particular solution a left factor free of K (`kernel_left_factor`), then (R = 0) a new variable t (`function_variable_solutions`: g(x), ∫g dx, ∫dx/g for an undefined function g; log x, atan x, …, xⁿ, e^(λx), 1/x, the quotient b/c for bⁿ⁻⁴/cⁿ), the normal form in t constant or solved as below; then the normal form u'' + I u = 0, y = exp(−∫P/2) u, I = Q − P²/4 − P′/2, matched against A x^(2k−2) + B x^(k−2) + C/x² (x shifted for I of degree 1 or 2) and A e^(2λx) + B e^(λx) + C: u in Bessel functions (B = 0) or Whittaker's M, W (Kummer's U as a Meijer G for 2μ an integer), z = α x^k or β e^(λx) and the Schwarzian of z in I. Else, two finite singular points and infinity, all regular: the exponents there (indicial equations) give y = (x − x₁)^r (x − x₂)^s ₂F₁(a, b; c; z), z = (x − x₁)/(x₂ − x₁) (Riemann's P-symbol), else, symmetric about the midpoint m (u P and Q even in u = x − m, Legendre's equation with equal exponents), s = (x − m)² and the same in s, √s = u; else the pair at infinity, z^(−a) ₂F₁(a, a − c + 1; a − b + 1; 1/z); both solutions checked at random points (deterministic, those where the series does not converge skipped) for the ODE and a nonzero Wronskian. Else, coefficients in trigonometric or hyperbolic functions of one argument u = c x (integer multiples of u expanded): the new independent variable t = sin u, cos u, tan u cot u, sin² u (sinh u, cosh u, tanh u, coth u, sinh² u, e^u, e^(2u)), each that makes the coefficients (g″ + P g′)/g′², Q/g′², R/g′² rational in t, solved as above in t until one succeeds. Last (R = 0): I = A + B1 e^(lx) + B2 e^(−lx) (A + B cos 2cx, sin, cosh) gives Mathieu's equation, y in `mathieuc`, `mathieus` (no numeric values in mpmath; the residual vanishes symbolically). Order n > 2: constant coefficients or Euler's equation (a_k = c_k/x^(n−k)): the roots of the characteristic (indicial) polynomial give the basis x^j e^(rx) (x^r log(x)^j) (`characteristic_basis`), returned directly for R = 0, else their y′/y as known solutions below. Otherwise `kernel_factor`: for a function K in the coefficients (f(x), sin(x)ⁿ) the greatest common right divisor M of the operators of the powers of K (zero test at random points), L = Q M; then Q u = R and M y = u, or the same for the adjoint (`kernel_left_factor`, Q free of K; order 2 too). Then products of 2 (order 3) or 3 (order 4) solutions of u″ + b₁u′ + b₀u = 0 (`symmetric_power`, R = 0), and P(θ)y + xᵐQ(θ)y = r, θ = x d/dx, r a sum of powers: ₚF_q at each root of P (`hypergeometric_solutions`; x^c exp(k x^h) where the roots are c, c + h, …; None where two roots differ by a multiple of m, logarithms). Otherwise an exponential solution y1 = exp∫k b (b from the coefficients, k a common root of the residual's coefficients), y = y1 u gives a linear equation of order n − 1 in u', recursively down to order 2 (Riccati) or 1 (quadrature); if the reduced equation is not solved, each further exponential solution y2 gives the reduced equation's particular solution d′/d + d (d = w2 − w, in its Riccati variable), and without any exponential solution a polynomial of degree ≤ 3 (`polynomial_solution`, coefficients from the ODE at random points) is tried as y1. Order ≥ 2 nonlinear, after Emden–Fowler: y = √w; if the ODE is linear in w = y² (y y‴ + 3 y′ y″ = w‴/2), solved as above and returned as y² = R; else the same for x(y) (d/dx = (1/x′) d/dy), returned as x = R(y) or x² = R(y). Then exact ODEs (after the exchange x ↔ y): the numerator of the ODE as a total derivative D F (`first_integral`: linear in its highest derivative y^(m), G = ∫A dy^(m−1) of its coefficient A, the rest of lower order continues, order 0 a function of x), F = K solved by `integrate_ode`, K renamed C1 |
| First-order ODEs with arbitrary functions of x and y (#276) | `function_arguments.py`, `integration.py` | y' = R(x, y) with f(u(x, y)) | An exact equation after a factor xⁱ yʲ e^(kx + ly) (`_exact_relation`), else an argument u of the functions as the new variable and s = x, y, y/x or another argument: ds/du = K(s, u) (`_in_new_variables`) separable (`_separated`) or linear in s, log s, a power or an exponential of s (`_linear_in`). The parts are values of K at fixed s or u, the form is tested at random points (`kernel_factors._vanishes`). Runs before `exact_solution`, only for equations with arbitrary functions |
| First-order ODEs with arbitrary functions of y' (#276) | `contact_curves.py`, `integration.py` | E(x, y, y') = 0 with f(u(x, y, y')) | Two functions s, t of x, y, p = y', arguments of the arbitrary functions, as coordinates on E = 0 (`_surface`); on a solution dy = p dx, thus ds/dt = K(s, t), solved by the forms of `function_arguments` (`_along`), or t = C1; where ∫ds/A(s) = ∫B(t) dt + C1 is not solved for s, a `ParametricSolution` with both parameters and this `relation`. s and t both constant on the solutions (contact bracket 0, `_in_involution`): F(s, t) = 0 with s = C1 and y' eliminated. y'² ± y² by the first integrals of y'' ± y = 0 (`_framed`), sqrt(y'² + 1) by polar coordinates (`_polar`). `_surface` checks the coordinates on E = 0 at random points. Runs first in `integrate_ode`, only for these equations |
| Second-order ODEs F(u, v, …) = 0, arguments constant on the solutions (#276) | `constant_arguments.py`, `integration.py` | y, y', y'' in arbitrary functions | y''' from du/dx = 0 for an argument u; d/dx of the ODE vanishes there (`_constant_on`). Three arguments: y', y'' eliminated from u = C1, v = C2 (`_eliminated`); else three-parameter curves (`_families`) from y''' = …, from u = C1, or from y'' eliminated between u and v, by `integrate_ode`; the ODE on them is the relation between the constants (`_on_curves`), solved for a constant or put into the solution (`_solved`). First choice: without integrals and I |
| Second-order ODEs with arbitrary functions by two quadratures (#276) | `reduced_curves.py`, `integration.py` | E(x, y, y', y'') = 0 | Coordinates s(x, y), z(x, y, y') with dz/ds = K(s, z) (`_in_pair`), from the arguments, bases of powers, y' with a factor (`_absorbing`) and (du/dx)²/(c u_y) for a term c f(u) (`_squares`, the autonomous case); z(s) or s(z) by `contact_curves._along` (`_first`), then x or y along the solution (`_second`; both roots where z is quadratic in y', `_slopes`). An ODE not solved for y'' gives E(s, z, dz/ds) = 0, solved by `contact_solution` (`_implicit`). Integrals stand as functions of their limit while the form of K is tested (`_integrated`). Not solved where only a relation between s and z is found |
| Second-order ODEs with known functions (#276) | `named_functions.py`, `integration.py` (`_by_named_functions`) | y'' = K(x, y, y') without arbitrary functions | `with_arbitrary`: the factors of each term of K in one variable, functions and powers of one argument, become arbitrary functions (first without, then with the rational powers of a variable); `_transformed` solves that ODE, `with_known` puts the known functions back (integrals of powers and exponentials by a rule); else `reduced_solution` on the ODE itself. Before the symmetry search, except for ODEs with rational powers only (`_rational_powers`): there after it, if it fails |
| The first-order equation that remains of these (#276) | `remaining_equations.py`, `integration.py` (`_remaining`) | the same, not linear, `partial=True` | After `_transformed` (all methods without symmetries) and before the symmetries: `exact_integral` (F(x, y, y') = C1, factors m(y), x m(y)), else `remaining_equation`: the pairs s, z of `reduced_curves` and some more (`_pairs`), each tested numerically first (`_is_function_of`: the Jacobian determinant of dz/ds, s, z vanishes, arbitrary functions replaced by polynomials in `_concrete`), only then expressed in s and z (`_expressed`) and checked numerically again; result a `PartialSolution` with `variable` s |
| Point transformations (#192) | `canonical_forms.py`, `integration.py` | ODE of any order, (sigma, rho) | `transform_ode`: v^(n) by total derivatives (`_highest_derivative`, first order directly), x and y solved from u = sigma, v = rho (`_transform_ode`, also used by the canonical forms); `back_transform`: relations by substitution and `_explicit`, curves by `_through` |
| `lie_solve` (#14) | `integration.py`, `canonical_forms.py` | 2nd/3rd order ODE | Canonical form of the symmetry class solved, back by `back_transform`; `integrate_ode` uses it for groups that are not solvable or when the generators fail |
| Invariants, canonical coordinates (#42) | `invariants.py` | one generator | Characteristic system by quadratures, else `dsolve` (fast hints); parameter z_k preferably one whose xi depends on z_k alone, parameters aside |
| Similarity reduction (#15) | `reduction.py` | PDE + generator | Invariants as new variables |
| Optimal systems (#44, experimental) | `optimal_systems.py` | Lie algebra | Adjoint action, numeric equivalence search |
| Group classification (#16) | `classification.py` | system with parameters | Janet bases split into disjoint parameter cases |
| Thomas decomposition (#58) | `thomas.py` | polynomial system | Split into simple systems (algebraic stage): `_decompose` runs `_step` depth first on immutable `_System`s; `normal_form=False` skips the Groebner normal form |
| Differential Thomas decomposition (#58 stage 3) | `differential_thomas.py`, `thomas.py` | polynomial PDEs, inequations, functions | rankings orderly, elimination or blocks; coefficients reduced modulo lower equations only where that shrinks the polynomial (`reduce_coefficients`); factors and resultants by python-flint, generators by index (SymPy's lookup by object dominated); `_DifferentialRing(_Ring)`: jets up to an order bound (raised on `_OrderBoundError`), total derivatives, Janet division from the last derivation; overrides the hooks `reductor` (Algorithm 3.3), `insert_equation` (3.2: requeues entries in the new cone, queues non-reductive prolongations once, `_System.prolonged`) and `is_coefficient` (independent variables are the coefficient field); the algebraic `_decompose` unchanged |
| Linear differential operators (#23) | `linear_operators.py` | coefficients rational in x | `LinearOperator`: composition by Leibniz, right division, `gcrd` and `lclm` by the (extended) Euclidean algorithm; `rational_solutions`: poles at the roots of the leading coefficient (after `polynomial_coefficients`), orders and degree from the indicial equations (`_pole_order`, `_degree_bound`), coefficients by `linsolve` (Schwarz Alg. 2.1); `right_factors` (Alg. 2.2, any order): principal parts and exponents of the solutions at each pole and at infinity (`_local_solutions`: Newton polygon, `twisted`), poles with one class of exponents or of degree > 2 jointly over the roots of the irreducible factor (`_conjugate`), per combination the polynomial solutions of the twisted operator; `loewy` (orders 1 to 3): the lclm of all irreducible right factors, then the quotient; order 2 factors of order 3 from the right factors of the `adjoint`. Used by `ode_classes.linear_solution` for coefficients rational in x |
| Hyperexponential integrals (#276) | `hyperexponential.py` | f with f'/f rational | `hyperexponential_integral`: int f = G f, G rational with G' + (f'/f) G = 1: its poles where f'/f has positive integer residues (`_denominator`, modulo the irreducible factors), its numerator by `linsolve`; without such a G no full `integrate` for symbolic powers. `rational_integral`: symbolic quadratic denominators by log and atan. Used by `integration._quadrature` and `ode_classes._exp_integral`, before SymPy's `integrate` |
| Partial results of linear ODEs (#276) | `partial_solutions.py`, `integration.py` | linear ODE of order ≥ 3 | `partial_solution`: known solutions (constant coefficients, `circular_solutions` (sinh, cosh, sin, cos u, x times these, numerically), `kernel_factor`, polynomial, exponential, right factors), M monic of least order vanishing on them, L = Q∘M; `PartialSolution`: the solutions, Q u = R, u = M y. `integrate_ode(partial=True)` returns it before any other search if order Q ≥ 2. No y known: `integrated`, solutions z of the adjoint (1, x numerically; `kernel_factor`, exponential) lower the order, M y = u with constants in u; `_linear` uses it for the general solution when order M = 1 |
| Linearization of ODEs (#47) | `linearization.py` | ODE linear in its highest derivative | `is_linearizable`: dimension and derived algebra (Lyakhov et al., Test I); `linearizing_system`: the conditions on phi, psi and the Laguerre-Forsyth coefficients, split by `differential_thomas_decomposition` (Test II); arbitrary functions as a lower block of the ranking; `generators_by_linearization`: all 8 generators of y'' = F from a commuting pair X2 = rho X1 among the found ones (t = rho, X1(u) = 1, u'' = f(t)), called by `LieSymmetries.generators` when fewer than 8 are found |
| Branches of an ODE (#72) | `symmetries.py`, `differential_thomas.py` | ODE polynomial in its derivatives | `branch_symmetries`: differential Thomas decomposition; `Branch` kind (ode, lower order, parameters), one equation in y each, symmetries of the ode and lower order branches |
| Scaling symmetries (#48) | `scaling.py` | equation | Linear algebra on exponents, no Janet basis |

## Corner cases and fallbacks

Most corner-case code sits in three places: equation preprocessing and the
expression-level fallback in `infinitesimals.py`, the solver's preprocessing and ansatz in
`solve.py`, and the field extensions in `coefficients.py`. Each entry names the input that
needs it; many cite the catalogue entry or issue that forced it.

### Determining equations (`infinitesimals.py`)

| Function | Input it handles |
| --- | --- |
| `determining_condition` + `split_jet_coefficients` | Fallback when the ring route returns None: infinitesimals or numerator with `Derivative`, `Subs` or arbitrary functions, or not polynomial in the jet coordinates |
| `_on_lower_derivative` | Equation not solvable for its highest derivative but linear in a lower one: u_t + F(u_xx) = 0 (#84) |
| `_algebraic_in_highest_derivative` | One square root of the highest derivative: Kamke 1.558 (#5) |
| `_power_generators` | Powers of jet variables with symbolic exponent: Kamke 6.57, y'' = a (x y' - y)^r |
| `_algebraic_generators`, `_power_remainder`, `helpers.grouped_coefficients` (also the solver's `_identity_coefficients`) | Rational exponents of jet variables, with relations G^q - b = 0; the pseudo-remainder by such a relation and the coefficients by the jet monomials term by term, not by Poly over a large domain |
| `_function_generators`, `_exp_generators` | log, atan, exp and arbitrary functions F(p) of jet variables as new generators |
| `_real_and_imaginary_parts` | I from trigonometric functions written as exponentials (real infinitesimals) |
| `_local_signs` | `Abs` and `sign`: constant sign locally |
| `_exact_numbers` | Floats in the equation, as rationals |
| `_lambert_w_rewritten` (`determining.py`) | LambertW identities: Kamke 1.565 (#77) |
| `_ode_system_reduction`, `_check_termination` | Systems of ODEs: substitution of leading derivatives must terminate (orderly ranking, every derivative in a value below its leader, #176) |
| `janet_basis_from_ode`, `is_janet_basis_of_ode` (`determining.py`), `_linear_system_ode` | A single ODE as a system of one equation: wrappers of the `_odes` functions; y(x) becomes the symbol y (#66) |
| `simplified_residue`, `_symbolic_powers` (`determining.py`) | Verification where `simplify` misses identities in symbolic powers (powers of a base whose exponents differ by a number, also over a common denominator, #184) or trigonometric functions (`expand_trig`) |
| `_substitution` (`determining.py`) | `verify_symmetries`: each derivative of a generator's components computed once for all determining equations, `subs` only as fallback (Kadomtsev-Pogutse, 632 equations) |

### Coefficient field (`coefficients.py`, `janet_basis.py`)

| Function | Input it handles |
| --- | --- |
| `_UnsupportedError` + `Coeff` expression mode | Atoms the field cannot represent: the coefficient stays a SymPy expression |
| `_trigonometric_normal`, `_FieldState._relations`, `drop_generators` | sin/cos, sinh/cosh with cos^2 + sin^2 = 1; finer trigonometric base |
| `_is_root_base`, `_root_normal`, `_FieldState.root` | One square root of a squarefree polynomial (sqrt(x^2 + y^2 + z^2), hydrogen atom; EqWorld ODE 3.11) as a generator s, every element kept linear in s with a denominator free of s (#176) |
| `_exponents_in_partial_fractions` | Exponents that are fractions of parameters: x^(l/(l + 2)) |
| `_derivative_of_compound` | d/dx f(y/x): arbitrary functions of non-symbol arguments |
| `_field_mul` | Huge numerators via python-flint (EqWorld 3.32); cross gcds first, no cancel of the product |
| `nonzero_factors`, `split_assumptions`, `parameter_conditions`, `singular_loci` | Divisions by factors that may vanish: parameter cases excluded, loci where the basis fails |

### Solver (`solve.py`)

| Function | Input it handles |
| --- | --- |
| `ansatz`, `ansatz_generators`, `candidate_functions` | Last step when the integration steps stall: monomials up to a degree, then log, sqrt, exp, sin/cos families (for an infinite algebra only those the system points to); `linearly_independent` keeps the solutions independent over the constants, by one random combination of the components at each random point |
| `_characteristic_exponentials` | Constant-coefficient equations in several variables: exp(x + t) for F_tt = F_xx |
| `_common_powers`, `_common_exponentials` | Symbolic exponents that SymPy merges: B^2 B^(c/a), exp(a x) |
| `_sines` | sin(n t), cos(n t) expanded so sin and cos split independently |
| `_powers_of_logs` | dsolve's exp(a log y) back to y^a |
| `_split_free`, `_divides_unevenly` | Splitting by coordinates free of the unknowns; poles at v = 0 |
| `_from_constants` | No equations left: one generator per constant |
| `_substituted`, `_linear_matrix`, `_nullspace` | The ansatz: its components' derivatives computed once per derivative; the condition matrix in one pass over the terms; the null space by exact row reduction (`DomainMatrix` over QQ or the rational functions in the parameters) |
| `symengine_backend.in_symengine`, `symengine_backend.substituted` | With the optional `symengine` (extra `fast`, module `symengine_backend.py`): substitution, differentiation, expansion and the numerator of the ansatz conditions in SymEngine, converted once each way (None where a result does not convert back, e.g. Derivative(f(y/x), y/x)); Dummy symbols mapped to plain ones and back; `DELIERIUM_SYMENGINE=0` turns it off. Not used for the determining equations: SymEngine merges (a+u)^(1/3) into the denominator's powers, a form the later steps handle more slowly |
| `commutators` | Called by `LieSymmetries.generators` for a finite algebra with an incomplete solution (then `generators_by_linearization` for dimension 8; with `linearize=True` also `canonical_form`'s transformation to v'' = 0 and `sl3_back`, slow: SymPy's `solve_riccati` in `_reduced_solutions`, #175): commutators of the found generators that are independent of them (Kamke 6.134, 6.184, 6.210) |

### Lie algebra and applications

| Module | Function | Input it handles |
| --- | --- | --- |
| `lie_algebra.py` | `_RationalAtPoints`, `_exponentials_as_powers`, `_values_at_points`, `_parameter_symbols`, `_exp_form` | Transcendental coefficients: evaluation at random points instead of exact algebra; roots and functions of parameters alone stay symbols (p = s**d keeps sqrt(p)**2 = p); hyperbolic functions written by exp in the span check (#202) |
| `lie_algebra.py` | `_jets_at_point`, `_vanishes_or_pole` | Base point where a coefficient has a pole or an assumed factor vanishes: sin(4 pi x) at integers; the candidate points (`_small_points`) are generated lazily, 8**9 do not fit in memory; `_vanishes_or_pole` first at random values of the remaining function values and parameters (nonzero there: no cancel) |
| `integration.py` | `_quadrature`, `ode_classes._simplified` (integrals kept: evaluated they may differ by a constant), `_direct_integral`, `_attempts`, `_differentiates_to`, `_generic`, `_absorbed`; `hyperexponential.hard_denominator` | Integrals that `integrate` cannot finish (also those of Bessel and hypergeometric functions: its parts rule may not end); wrong antiderivatives (depending on SymPy's cache), rejected by `_differentiates_to` at a random point (SymPy floats: no underflow to 0 = 0); Piecewise from special parameter values; constants in exponents |
| `integration.py` | `_agrees`, `_root` | Identity tests at random points instead of `simplify` |
| `invariants.py` | `_quadrature` (separable and linear characteristic equations before `dsolve`, #130), `_solutions` (whitelist of `dsolve` hints, matched alone by `helpers.matching_hints`, not by `classify_ode`'s every solver), `_is_zero`, `_without_abs`, `_cases`, `_local` | dsolve hints that never end; branches and regions (asinh(x/sqrt(t^2 - x^2)) for t > x); Piecewise; Abs |
| `riccati.py` | `_partial_fractions`, `_constant_of` | Riccati solutions SymPy misses (residues with parameters); special constants C = oo, 0 |
| `canonical_forms.py` | `_s31_j37`, `_s34_j37`, alternatives in `_s31`, `_s33`, `_s34`, `_tidy` | Janet types J3,7 vs J3,6; corrected formulas where Schwarz's book has errata; local simplification |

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
