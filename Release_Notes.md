# Release notes

Details are in the issues referenced. How delierium compares with other tools (SymPy,
sympy-extras, REDUCE's LIEPDE, ReLie, DIMSYM and SPDE, MathLie, symmgrp2020, BLAD, CoCoA,
Singular, GAP), entry by entry: [BENCHMARK.md](BENCHMARK.md).

## Roadmap

Plans, not promises: the order follows what users ask for and what the benchmarks show.

**Next**

* integrate_ode: the remaining Polyanin-Zaitsev gaps (3581 of 5876 solved and verified) ([#276](https://github.com/tapir442/delierium/issues/276))
* stepwise integration by a solvable symmetry algebra ([#43](https://github.com/tapir442/delierium/issues/43)); the toolbox for linear ODEs: syzygies and modules, Loewy decomposition beyond order 3 ([#23](https://github.com/tapir442/delierium/issues/23))
* catalogue: more sources ([#196](https://github.com/tapir442/delierium/issues/196), [#187](https://github.com/tapir442/delierium/issues/187), [#178](https://github.com/tapir442/delierium/issues/178), [#225](https://github.com/tapir442/delierium/issues/225)), the entries still too slow ([#176](https://github.com/tapir442/delierium/issues/176)); benchmark against Borgqvist's symSys ([#177](https://github.com/tapir442/delierium/issues/177))

**Later**

* beyond point and contact symmetries: nonclassical ([#24](https://github.com/tapir442/delierium/issues/24)), potential ([#22](https://github.com/tapir442/delierium/issues/22)), generalized symmetries and conservation laws ([#25](https://github.com/tapir442/delierium/issues/25)), adjoint-symmetries and first integrals ([#46](https://github.com/tapir442/delierium/issues/46), [#82](https://github.com/tapir442/delierium/issues/82)), λ-symmetries not from integrals polynomial in y′ ([#155](https://github.com/tapir442/delierium/issues/155)), approximate symmetries ([#26](https://github.com/tapir442/delierium/issues/26))
* the symmetry group: subalgebras of higher dimension ([#191](https://github.com/tapir442/delierium/issues/191)), identification beyond dimension 4 ([#200](https://github.com/tapir442/delierium/issues/200)), discrete symmetries ([#45](https://github.com/tapir442/delierium/issues/45)), finite transformations and new solutions from known ones ([#190](https://github.com/tapir442/delierium/issues/190)), systems with constraints ([#226](https://github.com/tapir442/delierium/issues/226))

**Research**

* equivalence groups ([#156](https://github.com/tapir442/delierium/issues/156)), complete symmetry groups ([#159](https://github.com/tapir442/delierium/issues/159)), mappings between equations ([#47](https://github.com/tapir442/delierium/issues/47)), boundary value problems ([#49](https://github.com/tapir442/delierium/issues/49)), stochastic ([#189](https://github.com/tapir442/delierium/issues/189)), difference ([#152](https://github.com/tapir442/delierium/issues/152)) and fractional ([#87](https://github.com/tapir442/delierium/issues/87)) equations; an experimental port to the Wolfram Language ([#230](https://github.com/tapir442/delierium/issues/230))

### 2.20.0
* Benchmarks: integrate_ode run again on the 132 Polyanin-Zaitsev equations verified since 2.19.0: 3581 of 5876 solved and verified (was 3449) ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: y″ = x⁻² (k y + A yᵐ) and y″ = A (a x + b)ⁿ (c x + d)^(−n−m−3) yᵐ, also with x and y exchanged, by the Emden-Fowler equation they are equivalent to: 35 more Polyanin-Zaitsev equations of 2.7 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: equations with exp, sinh, cosh, sin or cos of y, or roots of y′, like y″ = A x sinh(y) y′^(3/2), by a power or root of y′ as the new function, also with x and y exchanged: 32 more Polyanin-Zaitsev equations of 2.7 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: y″ = (a x² + b x + c) y^(−5/3) + k y^(−1/3) and equivalent equations by y = x′(t)^(3/2) and a linear equation of order 4: 20 more Polyanin-Zaitsev equations of 2.7 and 2.8.1; 37 equations of 2.4, 2.6.2 and 2.8.1 solved by this and the two steps above now verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: y″ = (A + B x^(−2/3)) y^(−5/3) and equivalent equations by the projective symmetries of x⁗ = k x^(−5/3): the last 4 Polyanin-Zaitsev equations of 2.7, and 4 of 2.4 and 2.6.2 ([#276](https://github.com/tapir442/delierium/issues/276))

### 2.19.0
* Benchmarks: integrate_ode run again on the 107 Polyanin-Zaitsev equations verified since 2.18.0: 3449 of 5876 solved and verified (was 3342) ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: modified Emden-Fowler equations y″ = k y′/x + A xⁿ yᵐ by z = xᵏ⁺¹: 19 more Polyanin-Zaitsev equations, now all of 2.6.1 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: two-term equations y″ = y′ˡ (A x^n₁ y^m₁ + B x^n₂ y^m₂) by transformations, among them u = y′¹⁻ˡ: 36 more Polyanin-Zaitsev equations of 2.4, 2.6.2 and 2.7, and 2 solved before now verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: y″ = A xⁿ yᵐ y′ˡ (y + k x y′) by Legendre's transformation or a first integral: 50 more Polyanin-Zaitsev equations, all but five of 2.6.3 ([#276](https://github.com/tapir442/delierium/issues/276))

### 2.18.0
* Benchmarks: integrate_ode run again on the 209 Polyanin-Zaitsev equations solved since 2.17.0: 3342 of 5876 solved and verified (was 3133) ([#276](https://github.com/tapir442/delierium/issues/276))
* `contact_symmetries`: contact symmetries of ODEs of order 3 and higher (infinitesimals that also depend on y′), e.g. all 10 of y‴ = 0 ([#157](https://github.com/tapir442/delierium/issues/157))
* integrate_ode: generalized Emden-Fowler equations y″ = A xⁿ yᵐ y′ˡ, also with fractional l, that discrete transformations link to one of four solved ones: 70 more Polyanin-Zaitsev equations, all of 2.3.1 and all but three of 2.5.2; shorter curves ([#155](https://github.com/tapir442/delierium/issues/155))
* integrate_ode: second-order ODEs with a first integral quadratic in y′ (or in x′ for x(y)), found without an ansatz by a Janet basis, solved by quadratures: 101 more Polyanin-Zaitsev equations ([#155](https://github.com/tapir442/delierium/issues/155))
* integrate_ode: second-order ODEs quadratic in y′ by a λ-symmetry (a first integral linear in y′) or by the linear equation for u = ∫ m dy: 36 more Polyanin-Zaitsev equations; also with x and y exchanged; with `partial=True` the equation that remains for 44 more ([#155](https://github.com/tapir442/delierium/issues/155))
* integrate_ode: the right root in y‴ = A y y′ (y″)ᵐ with a fractional or symbolic m (Polyanin-Zaitsev 3.2.4.28, 50, 125, 143, 3.3.3.26): the solutions held on another root of (y″)ᵐ ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: no `KeyError`, `ZeroDivisionError`, `RecursionError` or `ValueError` for six Polyanin-Zaitsev equations of 3.2 and 3.5: x^(n − 1) and x^(−2n) in one field of coefficients, zero recognized; `NotImplementedError` where there is no solution ([#276](https://github.com/tapir442/delierium/issues/276))
* Tests: 18 more Polyanin-Zaitsev equations verified, 13 of them solved before ([#276](https://github.com/tapir442/delierium/issues/276))

### 2.17.0
* Benchmarks: integrate_ode run again on the 841 open nonlinear Polyanin-Zaitsev equations of order 3 and more: 3133 of 5876 solved and verified (was 3118; 13 of the 15 were solved by 2.16.0 already) ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more with a quadratic q(x), like q² y‴ = f(y/q) or y‴ = k q⁻ⁿ⁻² yⁿ, by one order less; with `partial=True` the equation that remains for 10 more Polyanin-Zaitsev equations of 3.4, 3.5 and 4.2 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more by one order less also with xᵐ y or xᵐ exp(y) as the new variable and with sums of logarithms; `partial=True` for 34 more Polyanin-Zaitsev equations of 3.2, 3.4, 3.5 and 4.2 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: `partial=True` for all 35 open Polyanin-Zaitsev equations of section 5.2 with a fixed order (5 and 6): no symmetry search for exact ODEs that are reduced already (5.2.1.4-6: 15 s instead of minutes), no `TypeError` of SymPy's integrate (5.2.5.37); `NotImplementedError` for derivatives of symbolic order ([#276](https://github.com/tapir442/delierium/issues/276))
* Tests: 211 of the 231 open Polyanin-Zaitsev equations of section 5.2 with a symbolic order n, at one fixed order (5 or 6): 159 by a lower order, 52 by first integrals ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more: scalings of F(xᵏ y, xᵏ⁺¹ y′, …) = 0, logarithms of x and y in separate terms, integrating factors 1/y⁽ⁿ⁻¹⁾, 1/h(y⁽ⁿ⁻¹⁾) and 1/(y + f(x))²; Polyanin-Zaitsev 3.4.1.59 and 3.5.3.24 solved; no internal constant K1 left in integrals of a solution ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more in which y occurs only through u = G(d/dx) y with constant coefficients, like y⁗ − a² y = f(x, y″ + a y): u by an equation of order n − deg G, then a linear equation for y; the equation for u with `partial=True` ([#276](https://github.com/tapir442/delierium/issues/276))

### 2.16.0
* Benchmarks: integrate_ode run again on 1150 Polyanin-Zaitsev equations: 3118 of 5876 solved and verified (was 1982) ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more with y + g(x) as the new function, y⁗ = f(y + a eˣ) − a eˣ, or a x + b y + c and α x + β y + γ together, by one order less; with `partial=True` the equation that remains for 30 more Polyanin-Zaitsev equations of 3.4, 3.5 and 4.2 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: ODEs of second degree whose derivative is linear, 2 y y'' − y'² + f(x) y² + a, 2 y' y''' − y''² + f(x) y'² + a y² + b y + c and others: 8 more Polyanin-Zaitsev equations verified, 2 in Mathieu functions; `partial=True` returns the linear equation for 13 more ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: no factoring of ODEs that are not linear, whose time depended on chance (Polyanin-Zaitsev 2.9.3.19-21: 1 s instead of up to 15 min) ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: 2 y' y''' − 3 y''² = f(x) y'² + g(y) y'⁴, … + g(x) y'^(5/2)/y and … + g(y) y'^(7/2)/x by linear equations of second order: 26 more Polyanin-Zaitsev equations of section 3.4 verified; with `partial=True` the linear equations for the 50 others (`PartialSolution` with the new field `second`) ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more by first integrals: integrating factors h(x) times a monomial in y, y', …, repeated, two of them eliminate the highest derivative; ODEs linear in yᵏ with symbolic k; 18 more Polyanin-Zaitsev equations verified; with `partial=True` the equation in y, C1, … that remains, for 95 more ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: nonlinear ODEs of order 3 and more by one order less without a symmetry search (y or x does not occur, scalings, u = x y' − k y, u = y' − a y), then one quadrature; 106 more Polyanin-Zaitsev equations of sections 3.2-3.5 verified; with `partial=True` the equation of lower order that remains, for 539 of the 853 still open of 3.2-3.5 and 4.2 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: second-order ODEs with known functions or symbolic exponents, like y'' = a sinh(y)ⁿ y'² + b xᵐ y', as special cases of those with arbitrary functions, before the symmetry search: 168 more Polyanin-Zaitsev equations of sections 2.2-2.8 verified, solutions of others shorter and faster; both branches where y' is a square root ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode(..., partial=True): for second-order ODEs with arbitrary functions that are not solved, like y'' = f(x) g(y') or y'' = F(y/x, y')/x, the first-order equation that remains (`PartialSolution` with the new field `variable`); 104 of the 178 open Polyanin-Zaitsev equations of section 2.9 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: second-order ODEs with arbitrary functions, F(u, v, w) = 0 with arguments constant on the solutions, y'' = f(y) y'² + g(x) y', y'' = c(x) f(y/φ(x)) + …, x = f(y''), …, as a relation or a curve; 83 more Polyanin-Zaitsev equations of section 2.9 verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: first-order ODEs with arbitrary functions of y', Clairaut, Lagrange, F(u, v) = 0 with first integrals u and v, f(y'² ± y²), …, as a relation or a curve x(p), y(p); `ParametricSolution` with the optional fields `second` and `relation` for curves with two parameters and a relation between them; 73 more Polyanin-Zaitsev equations of section 1.8 verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: first-order ODEs with arbitrary functions of x and y, f(xⁿyᵐ), f(xⁿe^(ay)), f(sin x sin y), …, by the argument of the function as the new variable; 66 more Polyanin-Zaitsev equations of section 1.7 verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: particular solutions of Riccati equations also as −Q/P − k b(x) (handbook 2.1.2.17); no crash with symbols that have assumptions (`positive=True`) when SymEngine is installed ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: linear ODEs of order 3 and more by two integrating factors, and with coth(λx), tanh, cot, tan by the solutions sinh, cosh, sin, cos(λx) and x times these; 8 more Polyanin-Zaitsev equations verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode(..., partial=True): for linear ODEs without a known general solution a `PartialSolution`, the solutions found and the equation of lower order that remains, or (none found) the equation once integrated by an integrating factor; 213 of the 286 open Polyanin-Zaitsev equations of 3.1 and 4.1 ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: linear ODEs of order 3 and more in generalized hypergeometric functions (y‴ = a xᵝ y, right-hand sides of powers), and as squares or cubes of the solutions of a second-order equation (Airy, Mathieu, Legendre functions); 55 more Polyanin-Zaitsev equations verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: linear ODEs with an arbitrary function f(x) in the left or right factor or as the new variable (t = f, ∫f dx, ∫dx/f; also log x, atan x, e^(λx), xⁿ, 1/x, coth, cot, sin²), inhomogeneous equations with special functions, Whittaker functions for x²ⁿ and xⁿ⁻¹ together; 159 more Polyanin-Zaitsev equations verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: linear ODEs of order 3 and more with a function in the coefficients (f(x), sin(x)ⁿ, …) factored by it into two of lower order; an integral stays the same in all places of a solution; 136 more Polyanin-Zaitsev equations verified ([#276](https://github.com/tapir442/delierium/issues/276))
* integrate_ode: solutions of linear second-order ODEs free of a function in the coefficients (arbitrary f(x), sin(x)ⁿ, log(x)ⁿ, …), read off from its coefficients; 146 more Polyanin-Zaitsev equations verified ([#276](https://github.com/tapir442/delierium/issues/276))
* Benchmarks: exact solutions of PDEArena's smoke equations by similarity reduction as test cases for its solver; the Galilean invariance is broken at first order in the time step ([#262](https://github.com/tapir442/delierium/issues/262))

### 2.15.0
* integrate_ode: integrals of powers times exponentials of rational functions by a linear system instead of heuristics, symbolic quadratic denominators, Bessel and Whittaker solutions about any pole; 20 more Polyanin-Zaitsev equations verified ([#276](https://github.com/tapir442/delierium/issues/276))
* `LinearOperator.loewy`: Loewy decomposition for the orders 1 to 3, `adjoint`, irreducible right factors of order 2; integrate_ode uses the right factors for linear ODEs with rational coefficients; 46 more Polyanin-Zaitsev equations verified ([#23](https://github.com/tapir442/delierium/issues/23))
* Benchmarks: sympy-extras main 1d0c9578: 1 catalogue entry with a rejected published generator (was 73), as many generators as the dimension on 1315 of 1827 entries (was 1266 of 1819)
* `LinearOperator.right_factors`: the first-order right factors with rational coefficients (rational solutions of the Riccati equation), any order ([#23](https://github.com/tapir442/delierium/issues/23))
* integrate_ode: no heuristic integration of roots of sums with a symbolic power; Polyanin-Zaitsev 3.2.4.17 in seconds again, not hours ([#276](https://github.com/tapir442/delierium/issues/276))
* `LinearOperator`: linear ODE operators with rational coefficients, product, right division, gcrd, lclm, rational solutions ([#23](https://github.com/tapir442/delierium/issues/23))
* `LieSymmetries.generators(linearize=True)`: the rest of the 8 generators of y'' = F by the transformation to v'' = 0 of its canonical form; Hydon 4.1, Kamke 6.191, 6.192 complete (may take minutes) ([#175](https://github.com/tapir442/delierium/issues/175))
* `transform_ode` and `back_transform`: an ODE in new variables and its solutions back, public, any order ([#192](https://github.com/tapir442/delierium/issues/192))
* Release: the sdist as a pax tar archive (the format the sdist specification and PyPI require; uv_build writes GNU tar)
* integrate_ode: reduced ODEs without inherited symmetries integrated anew with their own symmetries (Hydon 6.2); 4 more Polyanin-Zaitsev equations verified, unsolvable ones take longer ([#43](https://github.com/tapir442/delierium/issues/43))
* Benchmarks: delierium's symmetries of PDEArena's smoke equations against its data and solver (pilot): reflection, scaling and s + c commute with the solver, walls and the semi-Lagrangian step break translations and boosts ([#262](https://github.com/tapir442/delierium/issues/262))

### 2.14.0

* Tests: 166 more Polyanin-Zaitsev equations in the slow test; 1978 of 5876 solved and verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: ODEs of order ≥ 2 linear in w = y² (y y‴ + 3 y′ y″ = w‴/2), solved as linear ODEs in w; 63 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: ODEs of order ≥ 2 linear, or linear in x², for x as a function of y; 8 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of order ≥ 3 by a second exponential (or a polynomial) solution when the reduced equation is not solved; 75 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of order ≥ 3 with constant coefficients or of Euler type by the roots of the characteristic (indicial) polynomial; 7 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* tests: the residual check takes Mathieu functions as free values, re-evaluates large cancelling values exactly and identifies equal antiderivatives; 31 more Polyanin-Zaitsev solutions verified (1.2.6.52 only on one branch) ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: exact ODEs of order ≥ 2 (a total derivative) by a first integral F = C1 and the ODE of lower order; 7 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* tests: the residual check of integrate_ode's solutions handles integrals in y(x) and indefinite integrals inside them; 127 more Polyanin-Zaitsev solutions verified ([#218](https://github.com/tapir442/delierium/issues/218))
* tests: the residual check takes integrals whose limit is an expression in x and y(x), and repeated integrals, as antiderivatives; 54 more Polyanin-Zaitsev solutions verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: first-order ODEs y' = M/N, M and N polynomials, by x as a function of y or of an invariant line y − k x − c (Riccati, Abel, integrating factor); 35 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: first-order ODEs y' = M/N with an integrating factor in x, y, x ∓ y, x² ∓ y², x y or y/x (exact equations included); 59 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: wrong antiderivatives from SymPy's `integrate` (cache-dependent) rejected by a derivative check, also where both sides underflow as complex numbers; fixes the order-dependent failure of PZ 2.1.3.36 ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of second order with the normal form A + B cos(2 c x) (sin, cosh) in Mathieu functions; 8 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of second order symmetric about the midpoint of their singular points (Legendre's equation with equal exponents) by s = (x − m)², else by solutions at infinity; 11 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: Abel equations y y' = F(x) y + c with ∫F in exp(±k x), cosh, sin, … by exchanged variables (a Riccati equation in exp(k x)); 13 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: Abel equations of the first kind by a particular solution (to the second kind), the second kind by the table with a shifted invariant variable; 20 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of second order with trigonometric or hyperbolic coefficients by t = sin, cos, tan (sinh, cosh, tanh, exp) of their argument; 34 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* Fixes: integrate_ode could hang on quadratures of Bessel and hypergeometric solutions (SymPy's integration by parts at random points; PZ 3.1.2.86 about one run in seven); they stay unevaluated ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of second order with three regular singular points (Riemann's P-symbol) in Gauss hypergeometric functions; 23 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))

### 2.13.0

* BENCHMARK.md: every tool rerun on the whole catalogue (2255 entries, delierium 2.12.0 + main); solver and integrate benchmarks read the right checkout
* integrate_ode: Riccati equations by a particular solution (ansatz from the coefficients) and two quadratures; 150 more Polyanin-Zaitsev equations solved and verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: Abel equations of the first and second kind with a constant or linear invariant; 24 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: generalized Emden-Fowler equations by discrete transformations (swap, projective map, Bäcklund transformation of order 3) to autonomous ones, solutions as parametric curves; 32 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of second order by a particular solution of the associated Riccati equation, reduction of order and variation of parameters; 382 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* Fixes: integrate_ode with generators kept a "solution" for the derivative that still held it inside an integral (Emden-Fowler y'' = A y²/x⁵ by its two symmetries); now curves ([#218](https://github.com/tapir442/delierium/issues/218))
* README: how to tackle an ODE no handbook lists, step by step (symmetries, their structure, integration, check)
* README: a guide for beginners, four Polyanin-Zaitsev equations solved by handbook transformations and by Lie symmetries side by side ([#244](https://github.com/tapir442/delierium/issues/244))
* integrate_ode: linear ODEs of second order without an elementary solution in Bessel and Whittaker functions (normal form u'' + I u = 0, I a sum of powers or exponentials); 159 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: Abel equations of the second kind by the handbook's table of solvable canonical forms (41 entries, misprints corrected); 45 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* integrate_ode: linear ODEs of order 3 and higher by exponential solutions (ansatz from the coefficients) and reduction of order; 262 more Polyanin-Zaitsev equations verified ([#218](https://github.com/tapir442/delierium/issues/218))
* Catalogue: the first-order ODEs of SymPy's infinitesimals heuristics tests (17); duplicate Madelung fluid entry removed ([#174](https://github.com/tapir442/delierium/issues/174))
* integrate_ode: SymPy and SymEngine failures (dsolve, solve, matrix rank, an overflow) end in unsolved instead of an error; the 123 Polyanin-Zaitsev errors rerun: 7 verified, 18 errors left ([#218](https://github.com/tapir442/delierium/issues/218))
* Performance: generators() of infinite algebras without the function families the system does not point to; linearly_independent on combined components (vacuum Maxwell: 30+ min to 55 s) ([#227](https://github.com/tapir442/delierium/issues/227))
* Fixes: integrate_ode on Polyanin-Zaitsev 1.1.4, 1.1.6, 2.5.2.29, 2.6.1.1, 2.6.1.6 (SymPy solve/dsolve failures, SymEngine conversion); canonical coordinates of S^2_{2,2} with c1 = d2 (Kamke 6.78, 6.174) ([#217](https://github.com/tapir442/delierium/issues/217))
* Tests: integrate_ode on the 6281 ODEs of Polyanin-Zaitsev's handbook; 332 of 5876 solved and verified, gaps in BENCHMARK.md ([#216](https://github.com/tapir442/delierium/issues/216))
* Code quality: `lists.py` with the Wolfram Language list functions missing from itertools/more-itertools; list handling by more-itertools idioms ([#231](https://github.com/tapir442/delierium/issues/231))
* Catalogue: linear and first-order PDEs from EqWorld (Polyanin) ([#195](https://github.com/tapir442/delierium/issues/195))
* Catalogue: 2D cubic Schroedinger system from LieNLSD; its claimed generators checked ([#174](https://github.com/tapir442/delierium/issues/174))
* Catalogue: Schwarz canonical forms (Examples 6.5-6.36), Olver Examples 2.58, 2.62, 2.65, Arrigo Examples 2.3, 2.12-2.16, Bluman-Kumei Exercises 3.3-7.2 ([#178](https://github.com/tapir442/delierium/issues/178))
* Catalogue: Mugan-Jrad, Kudryashov and Cosgrove Fif-IV equations from Levi-Sekera-Winternitz (five errata); Darboux, Born-Infeld, Monge-Ampere, Hamilton-Jacobi, nonlinear diffusion and Kramers equations from Fushchych-Shtelen-Serov; Abuloha et al. third-order ODEs, two more errata; Kozlov Kolmogorov backward equations ([#187](https://github.com/tapir442/delierium/issues/187))
* Catalogue: Ibragimov-Meleshko linearization examples from Archives of ALGA vol. 1; heat and KdV equations with their adjoints, vol. 3; Sachs equations, linearization and integrating-factor examples, polytropic gas dynamics, vol. 4, one erratum; acoustic bubble and zonal-flow models, vol. 9; Ibragimov, Selected Works I, Paper 21 ([#196](https://github.com/tapir442/delierium/issues/196))
* Catalogue: Starrett's examples and Steeb's list of symmetry vector fields ([#197](https://github.com/tapir442/delierium/issues/197)); solvable Emden-Fowler equations and their generalizations from Polyanin-Zaitsev, Tables 21-26 ([#194](https://github.com/tapir442/delierium/issues/194))
* Generators: Euler-type equations with a symbolic power of the variable no longer raise a TypeError ([#220](https://github.com/tapir442/delierium/issues/220))
* Catalogue: 16 entries from Stephani's book, one erratum ([#193](https://github.com/tapir442/delierium/issues/193)); 11 linear PDEs from Polyanin-Nazaikinskii ([#195](https://github.com/tapir442/delierium/issues/195))
* Catalogue: 13 entries from Güngör's review ([#198](https://github.com/tapir442/delierium/issues/198)) and 184 from the papers of #187 (telegraph, thin film, Painlevé, Cosgrove, Camassa-Holm/Hunter-Saxton, Kawahara, NLS, diffusion systems, ...), new errata in BENCHMARK.md ([#188](https://github.com/tapir442/delierium/issues/188))
* Coefficients: the square root of a squarefree polynomial is a generator of the field (hydrogen atom over 300 s -> 0.5 s, EqWorld ODE 3.11 Janet basis 4.6 -> 0.1 s); autoreduction passes cheaper (catalogue Janet bases 59 -> 55 s); Painlevé VI, EqWorld ODE 3.11 and the hydrogen atom in the catalogue ([#176](https://github.com/tapir442/delierium/issues/176))
* Janet basis: the incremental completion gives up earlier on coefficient growth; catalogue Janet bases about 10 % faster, CRC 2, 12.2.2 4.3 -> 1.5 s ([#176](https://github.com/tapir442/delierium/issues/176))
* Systems of ODEs and PDEs: a solved form whose substitution never ends (CRC 2, 15.8) is rejected at once instead of hanging ([#176](https://github.com/tapir442/delierium/issues/176))

### 2.12.0

* Janet basis: Gerdt–Blinkov's incremental completion with a priority queue and Janet trees before the passes; catalogue Janet bases 82.8 s -> 63.2 s; `assumed_nonzero()` may list other factors, mostly fewer ([#199](https://github.com/tapir442/delierium/issues/199), [#161](https://github.com/tapir442/delierium/issues/161))
* visualization: generators in 3D, and several 2D/3D projections side by side for more coordinates ([#182](https://github.com/tapir442/delierium/issues/182), [#201](https://github.com/tapir442/delierium/issues/201))
* Janet basis: autoreduce switches to smallest equation first when the coefficients grow; Painlevé V 42 s -> 0.4 s, Painlevé VI 40 s ([#139](https://github.com/tapir442/delierium/issues/139))

### 2.11.0

* verify_symmetries: powers whose symbolic exponents differ by a number only over a common denominator are combined; Gandarias, Venero, Ramirez (11) with symbolic n in the catalogue ([#184](https://github.com/tapir442/delierium/issues/184)).
* LieAlgebra: cosh and sinh recognized as combinations of exponentials in the span check ([#202](https://github.com/tapir442/delierium/issues/202)).
* canonical_coordinates: a KeyError inside SymPy's dsolve (Bluman-Kumei 4.138) no longer escapes ([#185](https://github.com/tapir442/delierium/issues/185)).
* Solver: the ansatz about 2.5 times faster (Kamke 6.93 37 -> 13 s, 6.185 56 -> 18 s): exact null space, condition matrix in one pass, derivatives of the ansatz once; with the optional extra `fast` (SymEngine) expansion and substitution there ([#181](https://github.com/tapir442/delierium/issues/181)).
* LieAlgebra: structure constants with roots of parameters (sqrt(f)) by the fast evaluation at points, the parameters kept as symbols: Huang-Li-Yu 1.10 95 s -> 0.1 s ([#181](https://github.com/tapir442/delierium/issues/181)).
* canonical_coordinates: the parameter of the characteristics chosen by its dependence on the coordinates, not on parameters: generalized Chen-Lee-Liu [2] 72 s and NotImplementedError -> 0.5 s, solved ([#181](https://github.com/tapir442/delierium/issues/181)).
* Janet basis: autoreduction no longer re-reduces by equations it already reduced by (CRC 2, 12.1.1.6 34 -> 6.6 s); fraction products cancelled crosswise before multiplying ([#181](https://github.com/tapir442/delierium/issues/181)).
* Determining equations with rational powers of jet variables: the pseudo-remainder by G^q = b term by term (Baumann 5.6.8, ZK, CRC 2 8.16.1: 92 -> 45 s together); coefficients by grouping the terms, not by Poly; prolonged infinitesimals once per variables and order: whole catalogue 301 -> 188 s, group classification of MBE 16 -> 11.6 s ([#181](https://github.com/tapir442/delierium/issues/181)).
* dsolve hints: only the fast ones matched (solver, canonical coordinates, integration), not every solver of `classify_ode`: Kamke 6.168 solver test 15 -> 7 s ([#181](https://github.com/tapir442/delierium/issues/181)).
* LieAlgebra.from_janet_basis: regular point checked at random values first, cancel only if needed: EqWorld ODE 3.17 18 -> 8 s ([#181](https://github.com/tapir442/delierium/issues/181)).
* verify_symmetries: the derivatives of a generator computed once for all determining equations: Kadomtsev-Pogutse 12.6 -> 5.7 s ([#181](https://github.com/tapir442/delierium/issues/181)).
* Determining equations of PDE and ODE systems: repeated equations found by one expansion each instead of one per pair: Kadomtsev-Pogutse (CRC 2, 15.7) > 120 s -> 6.5 s.
* Generators: an incomplete solution of a finite algebra is completed by commutators of the found generators (Kamke 6.134, 6.184, 6.210) and, for y'' = F with 8 generators, by linearization from a commuting pair (Kamke 6.178, 6.181, 6.185, 6.193) ([#175](https://github.com/tapir442/delierium/issues/175)).
* `integrate_ode`: first-order ODEs y' = f(y) and y' = f(x) directly by their translation, without
  a symmetry search: ODEBench 4 and 10 solved, 61 of 70 first-order catalogue ODEs instead of 59.
* Catalogue: 1355 entries (#173, [#178](https://github.com/tapir442/delierium/issues/178),
  [#174](https://github.com/tapir442/delierium/issues/174), [#160](https://github.com/tapir442/delierium/issues/160));
  equations are written with `D` for `Derivative`.
* BENCHMARK.md updated against #181 on all 1355 entries; the comparisons now cover the 185 PDE
  systems ([#181](https://github.com/tapir442/delierium/issues/181)).

### 2.10.0

* Python 3.12 no longer supported: delierium needs Python 3.13 or newer.
* Determining equations: rational powers of products of variables split for the coefficient
  field, `sqrt(u/x) = sqrt(u)/sqrt(x)` (locally): the Janet basis of the differentiated
  `x u' - u + sqrt(u/x)` in 0.1 s instead of over a minute
  ([#167](https://github.com/tapir442/delierium/issues/167)).
* Generators: the ansatz continues beyond `max_degree` (with higher powers of 1/x and the
  like) when the families of functions that helped fall short: all 8 symmetries of the differentiated
  Sinkala Example 2 (now 6 inherited, as in the paper), Arrigo 2.19 complete ([#166](https://github.com/tapir442/delierium/issues/166)).
* `inherited_symmetries`: point symmetries of first-order ODEs and systems from the
  differentiated equation (Sinkala); `integrate_ode` uses them first and solves 59 of the 70
  first-order catalogue ODEs instead of 32 ([#158](https://github.com/tapir442/delierium/issues/158)).
* Lie point symmetries of systems of PDEs (`overdetermined_system_pdes`, also through
  `lie_symmetries`); 8 systems in the catalogue ([#21](https://github.com/tapir442/delierium/issues/21)).
* `is_linearizable`, `linearizing_system`: linearization of ODEs by point transformations, from
  the symmetry algebra and by the differential Thomas decomposition
  ([#47](https://github.com/tapir442/delierium/issues/47)).
* Thomas decompositions: block rankings; factors and resultants by python-flint, up to 35x faster.
* New module `delierium.determining`: Janet bases of the determining equations and the
  verification of generators, moved out of `infinitesimals`; the old imports still work.

### 2.9.0

* `integrate_ode`: `ParametricSolution` x(p), y(p) where a first integral is not solved for the
  derivative (y'' = f(y'), y''' = f(y''), ...); fixed: an arbitrary function f in the ODE clashed
  with an internal name ([#43](https://github.com/tapir442/delierium/issues/43)).
* `branch_symmetries`: the branches of an ODE of degree > 1 in its highest derivative, with their
  inequations and symmetries ([#72](https://github.com/tapir442/delierium/issues/72)).
* `differential_thomas_decomposition`: differential Thomas decomposition of polynomial PDE systems
  with inequations; `branch_symmetries` uses it ([#58](https://github.com/tapir442/delierium/issues/58)).
* Catalogue: the Heston stochastic volatility equation.

### 2.8.3

* `JanetBasis`, `determining_janet_basis`, `LieSymmetries`: optional `timeout`, `max_order` and `progress`
  callback; `LimitExceededError` carries the progress ([#20](https://github.com/tapir442/delierium/issues/20)).
* `janet_basis_from_ode`, `is_janet_basis_of_ode`: wrappers of the `_odes` functions; the intermediate
  symbol is y instead of H ([#66](https://github.com/tapir442/delierium/issues/66)).
* `lie_solve`: second and third order ODEs by the canonical form of their symmetry class;
  `integrate_ode` falls back to it ([#14](https://github.com/tapir442/delierium/issues/14)).

### 2.8.2

* Kamke 6.171 and 6.219: the symbolic Janet bases take 0.3 s since 2.6.1; the last open problem
  of the README ([#19](https://github.com/tapir442/delierium/issues/19)).
* Determining equations of high order PDEs: only the prolongation components the equation needs;
  Qin et al. (5) 53 -> 0.8 s, 5.2 -> 0.2 GB ([#140](https://github.com/tapir442/delierium/issues/140)).
* Janet basis: set membership in autoreduce, expand only the terms that need it; catalogue
  Janet bases 6 % faster, without Painlevé V 12 % ([#142](https://github.com/tapir442/delierium/pull/142)).
* Docstrings: class docstrings for `JanetBasis` and `Dterm`, doctests for 22 helpers
  ([#145](https://github.com/tapir442/delierium/pull/145)).

### 2.8.1

* `split_jet_coefficients` and the prolongation as pipeline stages; `Architecture.md` describes
  the modules ([#135](https://github.com/tapir442/delierium/pull/135)).
* `thomas_decomposition` and `JanetBasis`: immutable states and step functions inside, results
  unchanged ([#134](https://github.com/tapir442/delierium/issues/134)).
* Fixed: `canonical_coordinates` ran out of memory on Orhan (10) and Bruzon, Garrido, Recio (6);
  separable and linear characteristic equations now by quadratures before `dsolve`
  ([#130](https://github.com/tapir442/delierium/issues/130)).
* Open problems solved, both now in the catalogue: `u'' = F(x, u, u')`, F arbitrary
  ([#18](https://github.com/tapir442/delierium/issues/18)), and `2 (K(u) u')' + x u' = 0`,
  K arbitrary, whose Janet basis now finishes in 2 s
  ([#17](https://github.com/tapir442/delierium/issues/17)); dimension 0 for a generic F, K.

### 2.8.0

* `LieSymmetries.symmetry_class()`: Schwarz's symmetry class of a second or third order ODE,
  from the Janet basis; agrees with his Appendix E up to errors there
  ([#12](https://github.com/tapir442/delierium/issues/12)).
* `canonical_form`: the transformation of a second or third order ODE to Schwarz's canonical
  form of its symmetry class ([#13](https://github.com/tapir442/delierium/issues/13)).
* `optimal_system`: the numeric equivalence search in floats (numpy, new dependency), the
  heat equation 8x faster ([#132](https://github.com/tapir442/delierium/pull/132)).

### 2.7.5

* Symmetry catalogue: 52 equations from articles in Symmetry (MDPI) and related preprints;
  BENCHMARK.md lists the errors found in the sources
  ([#128](https://github.com/tapir442/delierium/pull/128)).
* Fixed: `canonical_coordinates` could return s with |x - z|, valid only where x > z
  ([#128](https://github.com/tapir442/delierium/pull/128)).

### 2.7.4

* Symmetry catalogue: 21 equations from Cherniha (ed.), Lie and non-Lie Symmetries, with
  BENCHMARK.md rerun on them ([#126](https://github.com/tapir442/delierium/pull/126)).

### 2.7.3

* Fixed: a fraction of parameters in an exponent (x**(1/(l + 2) - 1)) could make the
  Janet basis too small ([#120](https://github.com/tapir442/delierium/issues/120)).
* BENCHMARK.md: all tools rerun on the 971-entry catalogue, with a performance section
  ([#123](https://github.com/tapir442/delierium/pull/123),
  [#124](https://github.com/tapir442/delierium/pull/124)).

### 2.7.2

* Fixed: `LieAlgebra` could abort the process (GMP overflow) on generators with products of
  exponentials ([#113](https://github.com/tapir442/delierium/pull/113)).
* Fixed: `scaling_symmetries` failed on the derivative of an arbitrary function of an
  expression, such as Φ′(σ) ([#118](https://github.com/tapir442/delierium/pull/118)).
* Symmetry catalogue: 185 equations from the CRC Handbook, Vols. 2 and 3
  ([#118](https://github.com/tapir442/delierium/pull/118)); BENCHMARK.md against
  sympy-extras master ([#117](https://github.com/tapir442/delierium/pull/117)).
* Internal code quality improvements
  ([#115](https://github.com/tapir442/delierium/pull/115)).

### 2.7.1

* Fixed: unevaluated derivatives of an arbitrary function of an expression (d/dx f(y/x), as
  other tools return them) were independent coefficients, so the Janet basis came out too
  small; found by the comparison in [BENCHMARK.md](BENCHMARK.md).

### 2.7.0

* Faster Janet bases (`determining_janet_basis` over the catalogue about 112 s → 102 s) and
  assumptions: `assumed_nonzero` factors by python-flint (Kamke 6.87, 6.219, 6.171 and
  EqWorld 2.2.5 took over 120 s each, now at most 2.2 s); results unchanged. Janet basis,
  `assumed_nonzero`, `parameter_conditions` and `singular_loci` together: Kamke 6.87
  1619 s → 0.5 s, Kamke 6.219 638 s → 1.7 s.
* `janet_basis_from_ode` on 338 scalar ODEs: 304.2 s in 1.0.0, 15.1 s now (median entry
  6.5x faster; 1.6x faster than 2.6.0):

  | | 1.0.0 | 2.6.0 | 2.6.1 | 2.7.0 |
  |---|---|---|---|---|
  | total | 304.2 s | 334.4 s | 16.5 s | 15.1 s |
  | without Kamke 6.219 | 88.4 s | 28.0 s | 15.0 s | 14.0 s |
  | median entry | 0.202 s | 0.053 s | 0.031 s | 0.030 s |
* Janet bases with large coefficients: `primitive` and large products by python-flint, and
  the reduction divides the two multipliers by their gcd; results unchanged on all 786
  catalogue entries. EqWorld ODE 3.32 about 190 s → 8.4 s, Painlevé V (over 300 s) 47 s;
  the catalogue 116 s → 105 s (flint), then 187 s → 158 s (gcd; with 3.32 and Painlevé V,
  2 processes at a time).
* Python 3.15.1 against 3.14.4, catalogue Janet bases (786 entries, the same bases): median
  entry 1.12x faster, total 155.5 s → 150.1 s; Painlevé V and EqWorld 3.32 slower (46.0 s →
  48.9 s, 8.3 s → 10.0 s), probably python-flint's generic abi3 wheel on 3.15.
* `delierium.multipliers`: the multipliers and nonmultipliers of the Janet division, moved
  out of `janet_basis`.
* Solver: new steps `solve_algebraic` and `integrate_known`, exponentials from characteristic
  equations in the ansatz; fixed spurious conditions from `exp(a*log(y))` next to `y**a`,
  `sin**2 + cos**2`, and `re`/`im` of symbolic roots.
  Complete generators for 525 of the 611 finite catalogue entries (was 511), none lost.
* `integrate_ode`: rational quadratures with symbolic denominators of high degree stay
  integrals (they exhausted the memory); random points with derivatives of arbitrary
  functions. 121 of the 176 catalogue ODEs with generators solved (was 115), none lost.
* Catalogue: EqWorld's ODEs 3.1-3.51, 5.1 and Painlevé I-V (56 entries), cross-checked with
  BLAD and REDUCE's LIEPDE where possible.
* Python 3.15 supported (CI tests 3.12-3.15).

### 2.6.1

* Faster determining equations and Janet bases; results unchanged. python-flint is a new
  dependency (gcd of the coefficients in the Janet basis).
* `determining_janet_basis` over the whole catalogue (730 entries, one process each):
  921 s in 2.6.0, 148 s with the python-flint gcd, 114 s in 2.6.1 (fewer `expand()` and
  `cancel()`: numerators and coefficients in sparse polynomial rings, no `cancel()` of the
  equations of a Janet basis, cheaper comparisons of the unknowns). Kamke 6.171 (over 600 s
  in 2.6.0) takes 3 s, EqWorld 2.2.5 457 s → 4 s, Kamke 6.219 307 s → 1.6 s.
* `janet_basis_from_ode` on the 342 scalar ODEs of the catalogue, the 338 that all three
  versions finish (1.0.0 fails on four, 2.6.0 on Kamke 6.171):

  | | 1.0.0 | 2.6.0 | 2.6.1 |
  |---|---|---|---|
  | total | 304.2 s | 334.4 s | 16.5 s |
  | without Kamke 6.219 | 88.4 s | 28.0 s | 15.0 s |
  | median entry | 0.202 s | 0.053 s | 0.031 s |

  Per entry (median) 2.6.1 is 6.4x faster than 1.0.0 and 1.6x faster than 2.6.0; the Janet
  bases equal those of 2.6.0 on all 338 entries. AMD Ryzen 9 7900X, Linux 7.0, Python
  3.14.4, SymPy 1.14.0, python-flint 0.9.0; 3 processes at a time, nice 19.

### 2.6.0

* `integrate_ode`: ODEs solved by quadratures along a solvable symmetry algebra, and
  `reduce_order` by one generator ([#43](https://github.com/tapir442/delierium/issues/43),
  [#14](https://github.com/tapir442/delierium/issues/14)).

### 2.5.0

* Experimental: `optimal_system`, one-dimensional optimal systems of a Lie algebra under the
  adjoint action, and `adjoint_matrix`, `adjoint_invariants` ([#44](https://github.com/tapir442/delierium/issues/44)).
* Faster determining equations and Janet bases (median 2.2x over the catalogue; polynomial
  equations in one polynomial ring).

### 2.4.0

* `invariants`, `canonical_coordinates`, `differential_invariants` of a given generator
  ([#42](https://github.com/tapir442/delierium/issues/42)).
* `similarity_reduction`: a PDE by a given generator in one independent variable less
  ([#15](https://github.com/tapir442/delierium/issues/15)).
* Every function has a doctest; the module doctests run with the tests.
* Fixed: derivatives of constants in the equations (a parameter set to 0 in (k u**-4 u_x)_x).

### 2.3.0

* `lie_symmetries`: determining equations, Janet basis, dimension, algebra and generators in
  one call ([#10](https://github.com/tapir442/delierium/issues/10)).
* `delierium.solve`: generators by an extensible solver, a list of steps, user steps
  included ([#9](https://github.com/tapir442/delierium/issues/9)); 410 of the 499 finite catalogue entries complete.
* Fixed: `group_classification` with roots of the parameters ([#83](https://github.com/tapir442/delierium/issues/83)); determining
  equations when the highest derivative is inside an arbitrary function ([#84](https://github.com/tapir442/delierium/issues/84)).
* The public functions check their arguments; `euler_operator(dependent, independent)`
  (`depend`, `independ` deprecated).

### 2.2.0

* `symmetry_algebra` and `LieAlgebra.from_janet_basis`: the Lie algebra of the point
  symmetries from the Janet basis, without solving the determining equations ([#11](https://github.com/tapir442/delierium/issues/11)).
* `LieAlgebra.type()`: the type of an algebra of dimension up to 4 in Lie's classification,
  with Schwarz's names ([#11](https://github.com/tapir442/delierium/issues/11)); `LieAlgebra.from_structure_constants`.
* `determining_janet_basis`: the Janet basis of the determining equations; its `rank()` is
  the dimension of the symmetry algebra ([#3](https://github.com/tapir442/delierium/issues/3)).
* `verify_symmetry`, `verify_symmetries`: check generators against the determining
  equations ([#4](https://github.com/tapir442/delierium/issues/4)).
* `scaling_symmetries`: scaling symmetries by linear algebra on the exponents ([#48](https://github.com/tapir442/delierium/issues/48)).
* A benchmark against SymPy and sympy-extras, `benchmarks/sympy_symmetries.py`, with its
  report ([#6](https://github.com/tapir442/delierium/issues/6)).
* Fixed: equations with complex coefficients lost their complex symmetries ([#6](https://github.com/tapir442/delierium/issues/6)).
* `verify_symmetry` uses the identities of the Lambert W function ([#77](https://github.com/tapir442/delierium/issues/77)).
* Fixed: `adjoint_frechet_derivative` returned the Fréchet derivative itself ([#50](https://github.com/tapir442/delierium/issues/50)).
* Catalogue: the examples and exercises of Hydon, Bluman and Anco, Bluman and Kumei ([#50](https://github.com/tapir442/delierium/issues/50));
  27 first order ODEs with a finite algebra ([#28](https://github.com/tapir442/delierium/issues/28)).

### 2.1.0

* `thomas_decomposition`: the algebraic Thomas decomposition into simple systems ([#58](https://github.com/tapir442/delierium/issues/58)).
* `group_classification` and `classify` use it: their cases are disjoint ([#58](https://github.com/tapir442/delierium/issues/58)).

### 2.0.0

Incompatible changes:

* `LHDP.p` is now `LHDP.terms`; unused methods of `LHDP` are gone.
* `frechet_derivative` and `adjoint_frechet_derivative` take `dependent`, `independent` and
  `test_functions`.
* `Context.divisors` is gone (see `LHDP.assumptions`); `find_integrable_conditions` and
  `matrix_order.insert_row` are no longer exported.

New:

* `group_classification` and `classify`: the cases of an equation or a linear system with
  parameters ([#16](https://github.com/tapir442/delierium/issues/16)).
* `LHDP.assumptions` and `JanetBasis.assumed_nonzero()`: the factors assumed nonzero ([#31](https://github.com/tapir442/delierium/issues/31)).
* `LieAlgebra`: the structure of the algebra of given generators ([#11](https://github.com/tapir442/delierium/issues/11)).
* Janet bases are minimal and reduced ([#54](https://github.com/tapir442/delierium/issues/54)); `JanetBasis.order` is an alias of `rank`.
* About twice as fast: the slow test suite takes 106 s instead of 217 s.

Fixed:

* Exponents with a parameter in a denominator ([#69](https://github.com/tapir442/delierium/issues/69)); trigonometric identities in the
  coefficients ([#61](https://github.com/tapir442/delierium/issues/61)); a term with two unknowns raises `ValueError`.

### 1.1.1

* `delierium.__version__`, read from the package metadata.
* Fixed: floats in equations ([#37](https://github.com/tapir442/delierium/issues/37)), arbitrary functions of expressions ([#36](https://github.com/tapir442/delierium/issues/36)), `Abs` and
  `sign` ([#51](https://github.com/tapir442/delierium/issues/51)), hyperbolic functions next to mixed derivatives ([#52](https://github.com/tapir442/delierium/issues/52)).
* Equations not polynomial in the derivatives ([#5](https://github.com/tapir442/delierium/issues/5)); every catalogue entry passes now.

### 1.1.0

* Fixed: symbolic powers of derivatives ([#39](https://github.com/tapir442/delierium/issues/39)), determining equations that vanish only after
  `simplify()` ([#38](https://github.com/tapir442/delierium/issues/38)), results that depended on the hash seed ([#40](https://github.com/tapir442/delierium/issues/40)).
* Catalogue: Baumann's worked examples ([#27](https://github.com/tapir442/delierium/issues/27)), the group classifications of the CRC
  Handbook, Vol. 1, and of papers with symbolic powers, and the equations of PDEBench,
  APEBench, Gabel et al., ODEBench, Ko et al., EqWorld, Kahlmeyer et al., PINNacle,
  PDE-FIND, Yang et al. and The Well.

### 1.0.2

* A coefficient field of its own for every Janet basis, about 20 % faster ([#30](https://github.com/tapir442/delierium/issues/30)).
* pylint and mypy are blocking in CI ([#8](https://github.com/tapir442/delierium/issues/8)); releases are published by trusted publishing
  ([#7](https://github.com/tapir442/delierium/issues/7)).
* `delierium.higher_infinitesimals` is removed (`overdetermined_system_pde` does it).

### 1.0.1

* `import delierium` no longer patches SymPy's `Derivative`.
* Catalogue: Kamke 1.535, a first order ODE with a finite symmetry algebra ([#28](https://github.com/tapir442/delierium/issues/28)).
* `kamke.ipynb` is removed ([#2](https://github.com/tapir442/delierium/issues/2)).

### 1.0.0

Had a hard time debugging and profiling (a Janet base is, after all, a Gröbner base, with all
its implications during computation), and claude was of great help to find and fix all the
next-to-last bugs.

The determining equations of ODEs, systems of ODEs and scalar PDEs, their Janet bases and
rank, and pictures; solving the determining equations for the infinitesimals is not part of
this release.
