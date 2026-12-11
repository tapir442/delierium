# delierium compared with other tools

How delierium 2.10.0 + #181 compares with other programs for Lie point symmetries, Janet bases and
Lie algebras, on the 1355 equations of its catalogue (`tests/symmetry_catalog.py`: 503 ODEs,
62 ODE systems, 790 PDEs from textbooks, handbooks, EqWorld and machine-learning
benchmarks, each with the dimension of its symmetry algebra and the published generators,
4507 in all; 1041 entries have a finite algebra).

Every difference between a tool and delierium was checked against delierium's determining
equations: a generator is a symmetry if and only if it satisfies them, and the dimension is
that of the Janet basis. Where a tool and delierium disagreed, delierium was right. For
each catalogue entry where a tool differs there is a row in the tool's file in `benchmarks/differences/`: the
equation, the dimension, what the tool returned, the generators it got wrong or missed, and
the cause. The dimension given is the catalogue's, the same as delierium's; *rejected*
generators fail delierium's determining equations (no symmetries); *missing* are published
generators outside the span of the tool's generators; *not closed*: the tool's generators are
not closed under commutators. The sources of the equations are in `tests/symmetry_catalog.py`;
the Kamke equations of chapters 1 and 2 are those of SymPy's test suite.

**Setup.** AMD Ryzen 9 7900X (12 cores, 24 threads), 29 GB, Linux 7.0; Python 3.14.4,
SymPy 1.14.0, python-flint 0.9.0. The full run of 2026-11-28 (delierium 2.7.2 + #121; 2.7.3
and 2.7.4 for the entries added on 2026-11-29) was updated on 2026-12-06 with delierium 2.10.0 + #181
(symengine 0.15.0; refresh-181.sh, HARDWARE-refresh-2026-12-06.md): every tool on the 316
entries added since (only-181.txt), and delierium's own runs (Janet bases and timings, BLAD,
CoCoA, Weyl algebras, solver, integrate_ode) on the whole catalogue; the other tools' results
for the earlier entries are those of 2026-11-28/29. Every entry in its own process with a
time limit (60 to 300 s, given per tool) and a memory limit, nice 19, at most 3 processes at
a time (5 for the later stages of 2026-12-06). The scripts are in `benchmarks/`, the raw
results in `benchmarks/tool-comparison/`; tools that may not be redistributed (MathLie,
ReLie, DIMSYM) are not included, nor their output.

"Not compared" covers what a tool cannot take (first order ODEs for MathLie, equations not
solved for a derivative, arbitrary functions of expressions for some), its timeouts, and
comparisons over the limits; such entries are counted in each tool's table but get no
paragraph.


## Contents

- [Summary](#summary)
- [Performance](#performance)
- [SymPy](#sympy)
  - [Entries that differ (39)](#entries-that-differ-39)
- [sympy-extras](#sympy-extras)
  - [Wrong generators (0)](#wrong-generators-0)
  - [Published generators rejected (66)](#published-generators-rejected-66)
  - [Fewer generators than the dimension (350)](#fewer-generators-than-the-dimension-350)
  - [Kamke chapters 1 and 2](#kamke-chapters-1-and-2)
- [LIEPDE (REDUCE)](#liepde-reduce)
  - [Entries that differ (75)](#entries-that-differ-75)
- [ReLie (REDUCE)](#relie-reduce)
  - [Entries that differ (51)](#entries-that-differ-51)
- [DIMSYM (REDUCE)](#dimsym-reduce)
  - [Entries that differ (12)](#entries-that-differ-12)
- [SPDE (REDUCE)](#spde-reduce)
  - [Entries that differ (256)](#entries-that-differ-256)
- [MathLie (Mathematica)](#mathlie-mathematica)
  - [Entries that differ (81)](#entries-that-differ-81)
- [symmgrp2020 (Maxima)](#symmgrp2020-maxima)
  - [Entries that differ (18)](#entries-that-differ-18)
- [BLAD (DifferentialAlgebra)](#blad-differentialalgebra)
  - [Entries that differ (0)](#entries-that-differ-0)
- [Janet bases, Groebner bases, Lie algebras](#janet-bases-groebner-bases-lie-algebras)
- [delierium alone](#delierium-alone)
- [Errors in the sources](#errors-in-the-sources)
- [Reproduction](#reproduction)


## Summary

| tool | computes | entries compared | same as delierium | differ |
|---|---|---|---|---|
| [SymPy 1.14](#sympy) | some generators of first order ODEs | first order ODEs only | see below | [see below](#entries-that-differ-39) |
| [sympy-extras fbca643a](#sympy-extras) | generators, polynomial ansatz of degree ≤ 2 | 1024 | 668 | 0 wrong; fewer by design |
| [LIEPDE (REDUCE)](#liepde-reduce) | generators (CRACK) | 1189 | 1114 | [75](#entries-that-differ-75) |
| [ReLie 3.0 (REDUCE)](#relie-reduce) | generators (CRACK) | 1258 | 1207 | [51](#entries-that-differ-51) |
| [DIMSYM 2.3 (REDUCE)](#dimsym-reduce) | generators | 1247 | 1235 | [12](#entries-that-differ-12) |
| [SPDE 1986 (REDUCE)](#spde-reduce) | generators | 1038 | 782 | [256](#entries-that-differ-256) |
| [MathLie 3.0 (Mathematica 15.0)](#mathlie-mathematica) | generators | 996 | 915 | [81](#entries-that-differ-81) |
| [symmgrp2020 (Maxima)](#symmgrp2020-maxima) | determining equations | 1157 | 1139 | [18](#entries-that-differ-18) |
| [BLAD (DifferentialAlgebra)](#blad-differentialalgebra) | Rosenfeld-Groebner, dimension | 792 | 792 | 0 ✅ |
| [CoCoA 5.4, Singular 4](#janet-bases-groebner-bases-lie-algebras) | Janet bases of polynomial ideals | 207 systems | 207 | 0 ✅ |
| [Singular Plural](#janet-bases-groebner-bases-lie-algebras) | Groebner bases in the Weyl algebra | 199 systems | 199 | 0 ✅ |
| [GAP 4](#janet-bases-groebner-bases-lie-algebras) | Lie algebra invariants | 770 algebras | 770 | 0 ✅ |

[↑ Contents](#contents)



## Performance

Wall-clock seconds per entry, on the entries both the tool and delierium answered, from the same runs as above (3 processes at a time, nice 19, so the times are those of a loaded machine). REDUCE packages: the REDUCE process including its start (about 0.05 s); MathLie: inside the Mathematica kernel; delierium and the Python tools: inside the worker process, without Python's start and imports; CoCoA, Singular and GAP: the time of the computation inside one session for all systems. The times count every answer, right or not. *tool failed*: entries delierium answered and the tool did not within its limits.

![Median seconds per entry, each tool and delierium on the same entries](benchmarks/tool-comparison/median-times.png)

Generators: delierium's `lie_symmetries(...).generators()` (finite entries, 300 s limit; the tools did all entries, so only the finite ones count here).

| tool | computes | entries | median s<br>tool / delierium | 90 % s<br>tool / delierium | total s<br>tool / delierium | tool faster | tool failed (limit) |
|---|---|---:|---:|---:|---:|---:|---:|
| sympy-extras fbca643a | generators (ansatz) | 1020 | 0.19 / 0.40 | 0.73 / 1.52 | 661 / 1459 | 762 | 15 (60 s) |
| LIEPDE | generators | 1025 | 0.090 / 0.40 | 0.27 / 1.53 | 376 / 1329 | 923 | 10 (120 s) |
| ReLie 3.0 | generators | 1022 | 0.13 / 0.41 | 0.61 / 1.53 | 496 / 1318 | 877 | 13 (120 s) |
| DIMSYM 2.3 | generators | 945 | 0.14 / 0.41 | 0.44 / 1.57 | 363 / 1311 | 827 | 8 (120 s) |
| SPDE 1986 | generators | 755 | 0.070 / 0.41 | 0.23 / 2.98 | 181 / 1362 | 673 | 235 (120 s) |
| MathLie 3.0 | generators | 873 | 0.21 / 0.37 | 2.26 / 1.29 | 2160 / 985 | 597 | 135 (120 s, 8 GB) |

Determining equations and dimension: delierium's determining equations (`overdetermined_system_pde`) for symmgrp; delierium's determining equations and Janet basis (the dimension) for BLAD, whose time includes delierium's determining equations, its input.

| tool | computes | entries | median s<br>tool / delierium | 90 % s<br>tool / delierium | total s<br>tool / delierium | tool faster | tool failed (limit) |
|---|---|---:|---:|---:|---:|---:|---:|
| symmgrp2020 (Maxima) | determining equations | 1284 | 0.18 / 0.090 | 0.28 / 0.34 | 363 / 243 | 307 | 40 (120 s) |
| BLAD (DifferentialAlgebra) | dimension (Rosenfeld-Groebner) | 792 | 0.050 / 0.16 | 0.35 / 0.41 | 308 / 225 | 755 | 12 (300 s) |

Janet bases and Lie algebras:

| tool | computes | entries | median s<br>tool / delierium | 90 % s<br>tool / delierium | total s<br>tool / delierium | tool faster | tool failed (limit) |
|---|---|---:|---:|---:|---:|---:|---:|
| CoCoA 5.4 (CPU time) | Janet basis of a polynomial ideal | 207 | < 0.001 / 0.003 | < 0.001 / 0.034 | 0.071 / 24 | 206 | 0 (–) |
| Singular 4 `rJanet` | Janet basis of a polynomial ideal | 207 | < 0.001 / 0.003 | < 0.001 / 0.034 | 0.021 / 24 | 203 | 0 (–) |
| Singular Plural | Groebner basis in the Weyl algebra | 199 | < 0.001 / 0.002 | 0.001 / 0.006 | 9.33 / 0.64 | 189 | 6 (60 s) |
| GAP 4 (CPU time) | Lie algebra invariants (GAP: and Levi decomposition) | 770 | 0.001 / 0.006 | 0.002 / 0.096 | 0.66 / 43 | 639 | 0 (–) |

- SymPy 1.14 (`infinitesimals(hint="all")`, 60 s): 58 entries answered, median 0.53 s; for the others it raises at once (NotImplementedError and errors) or times out (26).
- delierium's `integrate_ode` (300 s): the 174 solved ODEs median 0.80 s, 90 % 8.50 s.

[↑ Contents](#contents)



---

<div style="page-break-before: always"></div>

## SymPy

SymPy 1.14.0 (`infinitesimals`, `checkinfsol`): some generators of first order ODEs by heuristics; everything else raises NotImplementedError (`benchmarks/sympy_symmetries.py`, 60 s per task).

Catalogue (1355 entries), `infinitesimals(hint="all")`:

| result | entries |
|---|---:|
| error | 827 |
| notimpl | 444 |
| ok | 58 |
| timeout | 26 |

Kamke chapters 1 and 2: SymPy's generators of the first order ODEs (every heuristic separately), checked by delierium 2.10.0 + #181: 761 generators, 76 rejected. Every rejection was checked independently of delierium (the textbook condition for y' = F, or the branches); delierium was right in all of them.

### Entries that differ (39)

- [One branch of y' (26)](benchmarks/differences/sympy.md#one-branch-of-y-26): The ODE is of degree ≥ 2 in y'; SymPy solves it for y' and uses one root, so its generators are symmetries of one branch only, not of the equation (sympy/sympy#30643). delierium works with the equation as given.
- [Generator fails the symmetry condition (11)](benchmarks/differences/sympy.md#generator-fails-the-symmetry-condition-11): SymPy's heuristic returns a generator that fails the textbook condition η<sub>x</sub> + (η<sub>y</sub> - ξ<sub>x</sub>) F - ξ<sub>y</sub> F<sup>2</sup> - ξ F<sub>x</sub> - η F<sub>y</sub> = 0 for y' = F, checked independently of delierium.
- [nan as generator (2)](benchmarks/differences/sympy.md#nan-as-generator-2): SymPy's heuristic returns (nan, nan).

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## sympy-extras

sympy-extras fbca643a (master after 0.0.3; `symmetries`, `check_symmetry`): explicit generators by a polynomial ansatz of total degree ≤ 2, so a lower bound of the dimension (`benchmarks/sympy_symmetries.py`, 60 s per task).

| | entries |
|---|---|
| finite catalogue entries answered | 1024 of 1041 |
| as many generators as the dimension | 668 |
| fewer, all correct (degree ≤ 2) | 350 |
| wrong generators | 0 |
| published generators rejected by `check_symmetry` | 66 entries |

### Wrong generators (0)

None.

### Published generators rejected (66)

sympy-extras' `check_symmetry` rejects published generators that delierium confirms.

- [Regression after 0.0.3 (65)](benchmarks/differences/sympy-extras.md#regression-after-003-65): sympy-extras 0.0.3 accepts these generators, fbca643a rejects them; most equations have an arbitrary function of a compound argument, e.g. y'' = f(x + y) with (1, -1) (Upabjojr/sympy-extras#76).
- [Simplification without assumptions (1)](benchmarks/differences/sympy-extras.md#simplification-without-assumptions-1): The residue has ((1 - x)/(1 + x))<sup>A</sup> next to (1 + x)<sup>A + 2</sup> (1 - x)<sup>2 - A</sup>; it vanishes once the power is split, which holds on -1 < x < 1, where c(x) is real (checked with x = (1 - q)/(1 + q), q > 0). sympy-extras' `check_symmetry` simplifies without assumptions on x; delierium checks locally, for positive bases.
### Fewer generators than the dimension (350)

- [Polynomial ansatz of degree ≤ 2 (350)](benchmarks/differences/sympy-extras.md#polynomial-ansatz-of-degree--2-350): sympy-extras' ansatz has polynomials of degree ≤ 2 only, so it misses the generators of higher degree or with other functions; the ones it finds are correct. Where the published list has the missing generators, they are named.
### Kamke chapters 1 and 2

sympy-extras' generators of the first order ODEs, checked by delierium 2.10.0 + #181: 1059 generators, 0 rejected (0.0.2: 55, one branch of y', Upabjojr/sympy-extras#72, fixed in fbca643a).

[↑ Contents](#contents)



---

<div style="page-break-before: always"></div>

## LIEPDE (REDUCE)

Thomas Wolf's LIEPDE, the determining equations solved by CRACK (REDUCE CSL rev. 7335, 120 s; `benchmarks/reduce_symmetries.py`). The comparison checks the dimension, each generator against delierium's determining equations, the closure, and the published generators in the tool's span.

| result | entries |
|---|---|
| same dimension | 1117 |
| LIEPDE: one substitution in the rhs of another, not run | 85 |
| different dimension | 72 |
| LIEPDE needs a solved form | 37 |
| timeout | 22 |
| comparison crashed: exit code -9 | 10 |
| comparison crashed: exit code -6 | 4 |
| not converted: two equations with the same leading derivative | 3 |
| no result | 2 |
| read back failed: RecursionError: Stack overflow (used 8156 kB) during compilation | 1 |
| comparison timeout | 1 |
| read back failed: ValueError: -u*Derivative(noint(g0038 - 64*t*c<sub>142</sub>(t, x, y, z, u) - 16*t*c<sub>62</sub>(t, x, y, z, u) \| 1 \|


### Entries that differ (75)

- [Arbitrary function of an expression (41)](benchmarks/differences/liepde-reduce.md#arbitrary-function-of-an-expression-41): An arbitrary function of an expression (f(y/x), f(x y' - y), ...): LIEPDE takes it as an opaque operator of the variables, without the chain rule, and its splitting by the jet variables is too strong.
- [Fractional powers missed by CRACK (17)](benchmarks/differences/liepde-reduce.md#fractional-powers-missed-by-crack-17): CRACK (used by LIEPDE) misses generators with fractional powers of the dependent variable or of a derivative; DIMSYM finds them with the same input.
- [abs() from REDUCE's simplification (5)](benchmarks/differences/liepde-reduce.md#abs-from-reduces-simplification-5): REDUCE simplifies the power of a product with a fractional exponent in the input to an expression with abs(u1); abs breaks the scalings, and LIEPDE finds only those that survive it.
- [Rational generators missed by CRACK (3)](benchmarks/differences/liepde-reduce.md#rational-generators-missed-by-crack-3): LIEPDE's solver CRACK does not find all rational generators; DIMSYM, with the same input, finds them.
- [Same span, not recognized by delierium (3)](benchmarks/differences/liepde-reduce.md#same-span-not-recognized-by-delierium-3): LIEPDE gives e<sup>b x</sup> and e<sup>-b x</sup>, the source cosh(b x) and sinh(b x): the same span, but delierium's span check (LieAlgebra._coordinates_of) does not rewrite the hyperbolic functions as exponentials (#202).
- [Trigonometric functions of the dependent variables (2)](benchmarks/differences/liepde-reduce.md#trigonometric-functions-of-the-dependent-variables-2): sin, cos or cot of a dependent variable in the equation; LIEPDE splits the determining equations by them as independent functions (without sin<sup>2</sup> + cos<sup>2</sup> = 1) and loses the rotations.
- [Trigonometric functions taken as independent (1)](benchmarks/differences/liepde-reduce.md#trigonometric-functions-taken-as-independent-1): The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). LIEPDE splits the determining equations by them as independent functions (DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without cot = cos/sin and sin<sup>2</sup> + cos<sup>2</sup> = 1, so its conditions are too strong; the equation is linearizable, dimension 8.
- [Infinite part of a linear PDE lost (1)](benchmarks/differences/liepde-reduce.md#infinite-part-of-a-linear-pde-lost-1): For a linear PDE the generators φ d/du, φ any solution of the equation, make the algebra infinite; LIEPDE returns the finite part only.
- [Linearizable ODE, no symmetry found (1)](benchmarks/differences/liepde-reduce.md#linearizable-ode-no-symmetry-found-1): Linearizable (u = int e<sup>-int f dy</sup> dy gives u'' = g(x) u'); LIEPDE finds no symmetry, ReLie (also CRACK) the right dimension; not traced further.
- [Fractional power (u + a)**(-1/3) (1)](benchmarks/differences/liepde-reduce.md#fractional-power-u--a-13-1): LIEPDE multiplies the equation out with (u + a)<sup>17/3</sup> and finds only the translations; ReLie, also with CRACK, finds all six generators.

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## ReLie (REDUCE)

Francesco Oliveri's ReLie 3.0, also with CRACK (`benchmarks/relie_symmetries.py`; ReLie is not redistributed); compared as LIEPDE.

| result | entries |
|---|---:|
| same dimension | 1210 |
| different dimension | 48 |
| several roots for the leading derivative (one<sub>of</sub>), not solved | 25 |
| timeout | 25 |
| no result | 17 |
| comparison crashed: exit code -9 | 16 |
| comparison crashed: exit code -6 | 6 |
| comparison timeout | 4 |
| not converted: two equations with the same leading derivative | 3 |
| read back failed: NotImplementedError: the reduction of the system by its equations may not terminate | 1 |


### Entries that differ (51)

- [Arbitrary function of an expression (39)](benchmarks/differences/relie-reduce.md#arbitrary-function-of-an-expression-39): An arbitrary function of an expression (f(y/x), f(x y' - y), ...): ReLie takes it as an opaque operator of the variables, without the chain rule, and its splitting by the jet variables is too strong.
- [Fractional powers missed by CRACK (5)](benchmarks/differences/relie-reduce.md#fractional-powers-missed-by-crack-5): CRACK (used by ReLie) misses generators with fractional powers of the dependent variable or of a derivative; DIMSYM finds them with the same input.
- [Same span, not recognized by delierium (3)](benchmarks/differences/relie-reduce.md#same-span-not-recognized-by-delierium-3): ReLie gives e<sup>b x</sup> and e<sup>-b x</sup>, the source cosh(b x) and sinh(b x): the same span, but delierium's span check (LieAlgebra._coordinates_of) does not rewrite the hyperbolic functions as exponentials (#202).
- [Trigonometric functions taken as independent (1)](benchmarks/differences/relie-reduce.md#trigonometric-functions-taken-as-independent-1): The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). ReLie splits the determining equations by them as independent functions (DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without cot = cos/sin and sin<sup>2</sup> + cos<sup>2</sup> = 1, so its conditions are too strong; the equation is linearizable, dimension 8.
- [Free functions with too many arguments (1)](benchmarks/differences/relie-reduce.md#free-functions-with-too-many-arguments-1): ReLie takes the arguments of its free functions from REDUCE's global list after CRACK (fargs), which still has the variables CRACK started with: it returns f<sub>1</sub>(x, t), i.e. infinitely many generators; with f<sub>1</sub> = f<sub>1</sub>(x) its own condition gives the 5.
- [Rational generators missed by CRACK (1)](benchmarks/differences/relie-reduce.md#rational-generators-missed-by-crack-1): ReLie's solver CRACK does not find all rational generators; DIMSYM, with the same input, finds them.
- [Trigonometric functions of the dependent variables (1)](benchmarks/differences/relie-reduce.md#trigonometric-functions-of-the-dependent-variables-1): sin, cos or cot of a dependent variable in the equation; ReLie splits the determining equations by them as independent functions (without sin<sup>2</sup> + cos<sup>2</sup> = 1) and loses the rotations.

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## DIMSYM (REDUCE)

DIMSYM 2.3 (Sherring, Prince, Jerie), with its own solver (`benchmarks/dimsym_symmetries.py`; DIMSYM is not redistributed); compared as LIEPDE.

| result | entries |
|---|---:|
| same dimension | 1240 |
| not converted: 3 solutions for the leading derivative | 23 |
| timeout | 11 |
| not converted: 2 solutions for the leading derivative | 8 |
| different dimension | 7 |
| not converted: 4 solutions for the leading derivative | 4 |
| comparison crashed: exit code -6 | 4 |
| not converted: arbitrary function of _ξ_1 | 4 |
| comparison crashed: exit code -9 | 3 |
| not converted: arbitrary function of x<sup>n</sup> e<sup>a y</sup> | 3 |
| not converted: arbitrary function of u<sub>t</sub><sup>2</sup> - u<sub>x</sub><sup>2</sup> - u<sub>y</sub><sup>2</sup> | 3 |
| not converted: two equations with the same leading derivative | 3 |
| not converted: 6 solutions for the leading derivative | 2 |
| not converted: arbitrary function of y/x | 2 |
| not converted: arbitrary function of y e<sup>a x</sup> | 2 |
| comparison timeout | 2 |
| not converted: arbitrary function of x y'' | 2 |
| not converted: arbitrary function of e t | 1 |
| not converted: arbitrary function of a y + b x + c | 1 |
| not converted: arbitrary function of a x<sup>2</sup> + b x + c + y | 1 |
| not converted: arbitrary function of y/√x | 1 |
| not converted: arbitrary function of y/x<sup>k</sup> | 1 |
| not converted: arbitrary function of x<sup>n</sup> y<sup>m</sup> | 1 |
| not converted: arbitrary function of y<sup>m</sup> e<sup>a x</sup> | 1 |
| not converted: arbitrary function of y/ψ(x) | 1 |
| not converted: arbitrary function of x<sup>n</sup> y | 1 |
| not converted: arbitrary function of x y' - y | 1 |
| not converted: arbitrary function of x y'/y | 1 |
| not converted: arbitrary function of y' √(g(x)) | 1 |
| not converted: arbitrary function of a y + y'<sup>2</sup> | 1 |
| not converted: arbitrary function of y''/y' | 1 |
| not converted: arbitrary function of y'' e<sup>y'</sup> | 1 |
| not converted: arbitrary function of e<sup>x</sup>/y'' | 1 |
| not converted: arbitrary function of y''/y'<sup>2</sup> | 1 |
| not converted: arbitrary function of y'<sup>a - 2</sup> y''<sup>1 - a</sup> | 1 |
| not converted: arbitrary function of x<sup>1 - 2 a</sup> y''<sup>1 - a</sup> | 1 |
| not converted: arbitrary function of y'' e<sup>-b atan(y')</sup>/(y'<sup>2</sup> + 1)<sup>3/2</sup> | 1 |
| not converted: arbitrary function of y'' (x<sup>2</sup> + 1)<sup>3/2</sup> e<sup>-b atan(x)</sup> | 1 |
| not converted: arbitrary function of (2 x y'' + y')/y'<sup>3</sup> | 1 |
| not converted: arbitrary function of (x y'' - y'<sup>3</sup> - y')/(y'<sup>2</sup> + 1)<sup>3/2</sup> | 1 |
| not converted: arbitrary function of (x y'' + y'<sup>3</sup> - y')/(1 - y'<sup>2</sup>)<sup>3/2</sup> | 1 |
| not converted: arbitrary function of u(x, t)<sup>a</sup> e<sup>v(x, t)</sup> | 1 |
| not converted: arbitrary function of u(x, t)<sup>b</sup> v(x, t) | 1 |
| not converted: arbitrary function of u(x, t) v(x, t)<sup>3</sup> | 1 |
| not converted: arbitrary function of a u(x, t) + v(x, t) | 1 |
| not converted: arbitrary function of v(x, t) e<sup>b u(x, t)</sup> | 1 |
| read back failed: NotImplementedError: the reduction of the system by its equations may not terminate | 1 |
| not converted: arbitrary function of t<sup>a</sup> x | 1 |
| not converted: arbitrary function of x e<sup>-t</sup> | 1 |


### Entries that differ (12)

- [Same span, not recognized by delierium (5)](benchmarks/differences/dimsym-reduce.md#same-span-not-recognized-by-delierium-5): DIMSYM gives e<sup>b x</sup> and e<sup>-b x</sup>, the source cosh(b x) and sinh(b x): the same span, but delierium's span check (LieAlgebra._coordinates_of) does not rewrite the hyperbolic functions as exponentials (#202).
- [Trigonometric functions of the dependent variables (3)](benchmarks/differences/dimsym-reduce.md#trigonometric-functions-of-the-dependent-variables-3): sin, cos or cot of a dependent variable in the equation; DIMSYM splits the determining equations by them as independent functions (without sin<sup>2</sup> + cos<sup>2</sup> = 1) and loses the rotations.
- [Trigonometric functions taken as independent (1)](benchmarks/differences/dimsym-reduce.md#trigonometric-functions-taken-as-independent-1): The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). DIMSYM splits the determining equations by them as independent functions (DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without cot = cos/sin and sin<sup>2</sup> + cos<sup>2</sup> = 1, so its conditions are too strong; the equation is linearizable, dimension 8.
- [Determining equations left unsolved (1)](benchmarks/differences/dimsym-reduce.md#determining-equations-left-unsolved-1): With the symbolic power y<sup>n</sup> DIMSYM stops with four determining equations unsolved (its log: 'integrals left in'); the dimension of what it returns is 6, the equation is linearizable, dimension 8.
- [abs() in DIMSYM's own solution (1)](benchmarks/differences/dimsym-reduce.md#abs-in-dimsyms-own-solution-1): DIMSYM solves the determining equations with e<sup>abs(s) y</sup> (its log: 'found special function: e<sup>abs(p4)*x(3)</sup>'), then requires e<sup>4 abs(s) y</sup> and 1 to be linearly independent and loses the two generators e<sup>+-2 s y</sup> (d/dy -+ 3 s (u + a) d/du).
- [Not traced (1)](benchmarks/differences/dimsym-reduce.md#not-traced-1)

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## SPDE (REDUCE)

Fritz Schwarz's SPDE (1986), part of REDUCE (`benchmarks/spde_symmetries.py`); compared as LIEPDE.

| result | entries |
|---|---|
| same dimension | 914 |
| timeout | 251 |
| different dimension | 124 |
| comparison timeout | 4 |
| not converted: arbitrary function of _ξ_1 | 4 |
| not converted: arbitrary function of x<sup>n</sup> e<sup>a y</sup> | 3 |
| not converted: arbitrary function of u<sub>t</sub><sup>2</sup> - u<sub>x</sub><sup>2</sup> - u<sub>y</sub><sup>2</sup> | 3 |
| not converted: two equations with the same leading derivative | 3 |
| no result | 3 |
| comparison crashed: exit code -9 | 2 |
| not converted: arbitrary function of y/x | 2 |
| not converted: arbitrary function of y e<sup>a x</sup> | 2 |
| not converted: arbitrary function of x y'' | 2 |
| not converted: arbitrary function of e t | 1 |
| read back failed: SyntaxError: invalid syntax (<string>, line 1) | 1 |
| not converted: arbitrary function of a y + b x + c | 1 |
| not converted: arbitrary function of a x<sup>2</sup> + b x + c + y | 1 |
| not converted: arbitrary function of y/√x | 1 |
| not converted: arbitrary function of y/x<sup>k</sup> | 1 |
| not converted: arbitrary function of x<sup>n</sup> y<sup>m</sup> | 1 |
| not converted: arbitrary function of y<sup>m</sup> e<sup>a x</sup> | 1 |
| not converted: arbitrary function of y/ψ(x) | 1 |
| comparison crashed: exit code -6 | 1 |
| not converted: arbitrary function of x<sup>n</sup> y | 1 |
| not converted: arbitrary function of x y' - y | 1 |
| not converted: arbitrary function of x y'/y | 1 |
| not converted: arbitrary function of y' √(g(x)) | 1 |
| not converted: arbitrary function of a y + y'<sup>2</sup> | 1 |
| not converted: arbitrary function of y''/y' | 1 |
| not converted: arbitrary function of y'' e<sup>y'</sup> | 1 |
| not converted: arbitrary function of e<sup>x</sup>/y'' | 1 |
| not converted: arbitrary function of y''/y'<sup>2</sup> | 1 |
| not converted: arbitrary function of y'<sup>a - 2</sup> y''<sup>1 - a</sup> | 1 |
| not converted: arbitrary function of x<sup>1 - 2 a</sup> y''<sup>1 - a</sup> | 1 |
| not converted: arbitrary function of y'' e<sup>-b atan(y')</sup>/(y'<sup>2</sup> + 1)<sup>3/2</sup> | 1 |
| not converted: arbitrary function of y'' (x<sup>2</sup> + 1)<sup>3/2</sup> e<sup>-b atan(x)</sup> | 1 |
| not converted: arbitrary function of (2 x y'' + y')/y'<sup>3</sup> | 1 |
| not converted: arbitrary function of (x y'' - y'<sup>3</sup> - y')/(y'<sup>2</sup> + 1)<sup>3/2</sup> | 1 |
| not converted: arbitrary function of (x y'' + y'<sup>3</sup> - y')/(1 - y'<sup>2</sup>)<sup>3/2</sup> | 1 |
| read back failed: SyntaxError: expression cannot contain assignment, perhaps you meant "=="? (<string>, line 1) | 1 |
| not converted: arbitrary function of u(x, t)<sup>a</sup> e<sup>v(x, t)</sup> | 1 |
| not converted: arbitrary function of u(x, t)<sup>b</sup> v(x, t) | 1 |
| not converted: arbitrary function of u(x, t) v(x, t)<sup>3</sup> | 1 |
| not converted: arbitrary function of a u(x, t) + v(x, t) | 1 |
| not converted: arbitrary function of v(x, t) e<sup>b u(x, t)</sup> | 1 |
| read back failed: NotImplementedError: the reduction of the system by its equations may not terminate | 1 |
| not converted: arbitrary function of t<sup>a</sup> x | 1 |
| not converted: arbitrary function of x e<sup>-t</sup> | 1 |
| read back failed: NotImplementedError: Improve MV Derivative support in collect | 1 |
| read back failed: ValueError: -Derivative(ν(ρ), ρ)**2 is not linear homogeneous in the unknowns [c<sub>1</sub>(x, t \| 1 \|
| read back failed: ValueError: ν(m)*Derivative(ν(m), m) is not linear homogeneous in the unknowns [c<sub>1</sub>(x, t,  \| 1 \|


### Entries that differ (256)

- [Wrong η components (132)](benchmarks/differences/spde-reduce.md#wrong-η-components-132): SPDE (version of November 1986) computes wrong η components in today's REDUCE, by its own result(): y'' = 0 gives x<sup>2</sup> d/dx - x y d/dy instead of + x y d/dy. The dimension is right, the generators are not.
- [Generators that depend on the parameters lost (74)](benchmarks/differences/spde-reduce.md#generators-that-depend-on-the-parameters-lost-74): SPDE solves the determining equations for generic values of the parameters and loses the generators that depend on them: scalings whose exponents combine the parameters, factors like e<sup>-b m t</sup>.
- [Remaining conditions incomplete (46)](benchmarks/differences/spde-reduce.md#remaining-conditions-incomplete-46): SPDE's remaining conditions are incomplete, so it reports more generators than there are (its wrong η components enter too).
- [Non-polynomial function of a derivative (2)](benchmarks/differences/spde-reduce.md#non-polynomial-function-of-a-derivative-2): SPDE splits the determining equations only by polynomial dependence on the derivatives; with F(w<sub>xx</sub>) or e<sup>3 atan(u<sub>x</sub>)</sup> its conditions are wrong.
- [Generators lost (2)](benchmarks/differences/spde-reduce.md#generators-lost-2): SPDE's solution of the determining equations loses generators; not traced further.

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## MathLie (Mathematica)

Baumann's MathLie 3.0 under Mathematica 15.0, one kernel per entry, 120 s and 8 GB (`benchmarks/mathlie_symmetries.py`; MathLie and its output are not redistributed). MathLie does not take first order ODEs. Where free functions or unsolved conditions remain, the dimension is the rank of the remaining conditions in an elimination Janet basis; where that is not possible (unsolved linear ODEs, special functions) the entry is not compared.

| result | entries |
|---|---:|
| same dimension | 923 |
| timeout | 134 |
| first order ODE: not supported | 133 |
| different | 73 |
| remaining conditions not solvable for the comparison | 44 |
| out of memory | 37 |
| unexpected | 11 |

### Entries that differ (81)

- [Generators that depend on the parameters lost (41)](benchmarks/differences/mathlie-mathematica.md#generators-that-depend-on-the-parameters-lost-41): MathLie solves the determining equations for generic values of the parameters and misses the generators whose exponents or factors combine them.
- [Determining equations not solved completely (28)](benchmarks/differences/mathlie-mathematica.md#determining-equations-not-solved-completely-28): MathLie does not solve the determining equations completely; the generators it returns are correct.
- [Too few conditions, infinite algebra (10)](benchmarks/differences/mathlie-mathematica.md#too-few-conditions-infinite-algebra-10): MathLie leaves too few conditions (ξ, η partly unresolved), so the algebra comes out infinite.
- [Solutions of the determining equations lost (1)](benchmarks/differences/mathlie-mathematica.md#solutions-of-the-determining-equations-lost-1): MathLie's determining equations are right (delierium's Janet basis of them, from DeterminingEquations, has rank 8: the equation is linearizable), but its solver returns ξ = k1, η = 0 only: it loses the solutions of the system with trigonometric coefficients.
- [Indeterminate in the generators (1)](benchmarks/differences/mathlie-mathematica.md#indeterminate-in-the-generators-1): MathLie's generators contain Indeterminate or ComplexInfinity (from its solution in hypergeometric functions), so they are no generators.

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## symmgrp2020 (Maxima)

Hereman's symmgrp2020.max (Champagne, Hereman, Winternitz) computes the determining equations; delierium computes their Janet basis, so the comparison is by dimension (`benchmarks/symmgrp_symmetries.py`, 120 s). symmgrp splits only polynomial dependence on the derivatives, so equations with √(u'), e<sup>u<sub>x</sub></sup>, F(u<sub>x</sub>) keep derivatives in its determining equations; those are not compared.

| result | entries |
|---|---:|
| same dimension | 1139 |
| symmgrp left derivatives of u in its equations | 144 |
| symmgrp timeout | 40 |
| different dimension | 18 |
| Janet basis timeout | 8 |
| not converted: two equations with the same leading derivative | 3 |
| symmgrp failed | 2 |
| read back failed: TokenError: ('unexpected EOF in multi-line statement', (1, 89833)) | 1 |


### Entries that differ (18)

- [One branch of y' (18)](benchmarks/differences/symmgrp2020-maxima.md#one-branch-of-y-18): The equation is of degree ≥ 2 in y'; symmgrp needs it solved for y' and takes one root, a first order ODE in solved form, whose algebra is infinite. The whole equation has a finite algebra (delierium works with the equation as given).

[↑ Contents](#contents)

---

<div style="page-break-before: always"></div>

## BLAD (DifferentialAlgebra)

Boulier's BLAD through DifferentialAlgebra: the Rosenfeld-Groebner decomposition of delierium's determining equations with an orderly ranking; the dimension is the number of parametric derivatives (`benchmarks/blad_crosscheck.py`, 300 s). BLAD takes rational coefficients only.

| result | entries |
|---|---|
| agree | 792 |
| not supported (function) | 365 |
| not supported (power) | 172 |
| RuntimeError: out of memory error | 7 |
| RuntimeError: out of time error | 5 |
| NotImplementedError: the reduction of the system by its equations may not terminate | 3 |
| RuntimeError: bad function syntax (approx. error location: [f(ρ --> ) <-- *Derivative(RHO(x, \| 3 \|
| RuntimeError: non already existing key expected | 2 |
| RuntimeError: bad Derivative(...) syntax (approx. error location:  y, z, t, ρ, u, v, w, p),  | 2 |
| RuntimeError: known symbol expected (approx. error location: Y(x, y, u, v, p, om), om) + --> I | 1 |
| RuntimeError: known symbol expected (approx. error location: X(x, y, u, v, p, om), om) + --> I | 1 |
| RuntimeError: bad Derivative(...) syntax (approx. error location:  u, v, p, w, l1, l2, l3, l4  \| 1 \|
| RuntimeError: known symbol expected (approx. error location: [ --> I <-- *Derivative(PS(x, t,  \| 1 \|

### Entries that differ (0)

None.

[↑ Contents](#contents)



---

<div style="page-break-before: always"></div>

## Janet bases, Groebner bases, Lie algebras

- **CoCoA 5.4 and Singular 4** (`benchmarks/cocoa_janet.py`): linear systems with constant
  coefficients are polynomial ideals, and the minimal reduced Janet basis of an ideal is
  unique for a term order. 207 systems (7 from the literature, 200 random): delierium's
  Janet basis, CoCoA's `JanetBasis` (JBMill) and Singular's `rJanet` are the same for
  207.
- **Singular Plural** (`benchmarks/weyl_janet.py`): systems with polynomial coefficients as
  left ideals of the Weyl algebra (the Leibniz rule); each basis reduces the other to zero,
  and the leading derivatives agree. 205 systems: 199 agree, 0 differ, 6 Plural timeouts
  (60 s).
- **GAP 4** (`benchmarks/gap_lie_algebra.py`): for the 774 complete generator lists of finite
  algebras in the catalogue, delierium's structure constants as
  `LieAlgebraByStructureConstants`: derived and lower central series, solvability,
  nilpotency, center and Killing form agree for all 770 that GAP can take (4 skipped: the
  constants are not rational at the parameter values).

[↑ Contents](#contents)



## delierium alone

- Dimension: right for all 1355 entries (`pytest -m slow`); all 4507 published generators
  confirmed by its determining equations.
- Generators by its solver (`lie_symmetries(...).generators()`): complete for 933 of the 1041
  finite entries; every generator it returns is verified (4 errors).
- `integrate_ode` with the catalogue's generators: 174 of the 261 ODEs solved
  (68 unsolved, 16 timeouts at 300 s, 3 errors).
- `integrate_ode` on Polyanin-Zaitsev's handbook (#216): 1393 of 5876 ODEs solved and
  verified (266 solutions not verified, 2702 unsolved, 1496 timeouts
  at 20-60 s, 17 errors, 1 crash, 1 out of memory; the 309 Riccati equations of
  chapter 1 rerun with #218: 150 verified; the 253 Abel equations (1.3, 1.4.1) rerun:
  24 more verified; the 57 Emden-Fowler equations with a chain of discrete
  transformations rerun: 32 more verified; the 906 linear equations of second order rerun:
  382 more verified; the 1029 linear equations of order 3 and higher rerun: 262 more
  verified; the 123 errors rerun after fixes of SymPy failures: 7 verified, 18 errors left; the 380
  unsolved first-order equations of Abel form rerun with the table of solvable Abel
  equations: 45 more verified; the 500 unsolved linear equations of second order and the
  562 unsolved linear equations of order 3 and higher rerun with Bessel and Whittaker
  solutions: 159 more verified; only improved results kept); the gaps by section in
  [benchmarks/differences/polyanin-zaitsev.md](benchmarks/differences/polyanin-zaitsev.md).
- Not supported: systems of PDEs (#21); Painleve VI and EqWorld ODE 3.11 (the Janet basis
  exceeds 6 GB).

[↑ Contents](#contents)



## Errors in the sources

Misprints and wrong statements found while building the catalogue, each checked against
delierium's determining equations; details in the `note` of the entry in
`tests/symmetry_catalog.py`.

Books:

- Ibragimov (ed.), CRC Handbook, Vol. 1 (1994):
  - 10.5, p. 134: `q = ±u**u` for `±u**n`.
  - 10.8, p. 156, anisotropic diffusion: a1 x d/dx + a2 y d/dy - 2 d/du, the sign of 2 d/du is wrong.
  - 10.10, p. 164, both potential hyperbolic heat equations: U4 has 2l - n (2l - m) for l + n (l + m) and is no symmetry.
  - 10.11, p. 169: ν X d/dx for ν x d/dx.
  - 11.8, p. 193: u-component of X4 -μ (x + γ t) u/(3 β) for +μ (x - γ t) u/(3 β).
  - 11.10, p. 196: X3 = t d/dt + 3x d/dx + 2u d/du is no symmetry; it is x d/dx + u d/du.
  - 12.4.1, p. 209: X5 = x d/dx - u d/du for x d/dx - u/2 d/du.
  - 12.4.2, p. 216: d/dx for x d/dx in Y5; 12.4.3, p. 215: d/dt for t d/dt in X6.
- Ibragimov (ed.), CRC Handbook, Vol. 2 (1995), 17.11.2, p. 448: X6 of the 3D
  Khokhlov-Zabolotskaya equation is the 2D one and no symmetry.
- Schwarz, Algorithmic Lie Theory (2008), Appendix E:
  - Kamke 3.45: class `S^3_7` in the table (p. 412), `S^3_{4,5}` in the listing (p. 414); 4 is right.
  - Kamke 6.126: class 8 in the table, two generators in the listing; 2 is right.
  - Kamke 6.219, p. 410: square lost in the equation (`c**2`), the generator off by a factor a.
  - Kamke 6.243, p. 411: class `S^2_{2,1}` holds only for b = 0.
  - Kamke 6.244, p. 411: class `S^2_{3,2}`, but the algebra is solvable (l3,2, c = -1): `S^2_{3,3}`.
  - Kamke 7.12, p. 412: class `S^3_{4,4}`, but his generators span sim(2), l4,10 over C: `S^3_{4,1}`.
  - Theorems 5.9 and 5.14: group g27 for g25 in `S^2_{2,2}` and `S^3_{2,2}`; Corollary 5.3:
    the nonsolvable four-dimensional algebra is that of `S^3_{4,2}`, not `S^3_{4,1}`.
  - Theorem 6.13: in (6.31) the coefficients of σ<sub>y</sub> and ρ<sub>y</sub> need the opposite sign
    (Example 6.13 with x and y exchanged); (6.30) has an undefined f.
  - Theorem 6.31 a), (6.74): in the third equation the coefficient of ρ<sub>x</sub> needs the opposite
    sign (σ = x, Kamke 3.7 and 3.33; (6.75) for A and B is right).
  - Theorem 6.33 b), (6.91): ρ<sub>1</sub> = exp ∮ J1 dx + (J2 + σ<sub>yy</sub>/σ<sub>y</sub>) dy, printed with J2 dx
    (Example 6.39 has J1); Example 6.39: J4 = 6x/(y³(x - 1)) = -B1, printed with a minus sign.
  - Theorem 6.13 b), (6.32): the second equation for ρ lacks the + before (a2 c<sub>1</sub>/2 - a3)ρ<sub>x</sub>.
  - Theorems 6.10 b), 6.11 b), 6.12 b), 6.13 b): for a J3,7 Janet basis the coefficients of
    the equation for ξ<sub>x</sub> are named a2 (of η) and a3 (of ξ), there is no a1; Appendix B
    does not say so.
  - Theorem 6.10 b), (6.20): R<sub>y</sub> = (-R² + αR + B)/c - c<sub>x</sub>R/c² with α = a2 c + a3,
    printed with the opposite signs; B<sub>y</sub> = 2 a2 B, printed 2 (c<sub>x</sub> + a3 c)/c² B; B is
    rational: 4c²B = a2 c³c<sub>y</sub> + a3 c c<sub>x</sub> + c⁴a2<sub>y</sub> - c³a2<sub>x</sub> + c³a3<sub>y</sub> - c²a3<sub>x</sub> + c c<sub>xx</sub> - 2c<sub>x</sub>²
    (from the integrability of the system for R); counterexample: CRC Vol. 3, 8.2.2, L3;8 III,
    σ = x + y, ρ = y - x.
  - Example 6.22: the canonical form v''' v⁵ + 3 v'' v' v⁴ + 2 v'' v² + 1 = 0 has only d/du; with
    2 v'' v³ it has the algebra of `S^3_{3,2}`.
- Zwillinger, Handbook of Differential Equations (3rd ed.), Table 82.5: for y'' = C exp(y') the generator
  x d/dx + (x + y) d/dy is no symmetry; x d/dx + (y - x) d/dy.
- Steeb, Continuous Symmetries ... (2nd ed., 2007), Section 13.2, stochastic Fokker-Planck equation: the generators of
  cases 3 and 4 fit C = g²/2, not the printed C = g/2; case 3: Z4 = e^t d/dx (printed e^t d/dt); case 4:
  Z5 = t x d/dx - (ln x + t/2) u d/du (printed without the factor t).
- Stephani (1989), Exercise 8.4.4, p. 79: X1 = y d/dx - x d/dy is no symmetry of y'' = 2(xy' - y)/x²;
  y d/dx + (x + 2y²/x) d/dy.
- Bluman, Anco (2002), (3.264): four symmetries with d/dy; d/dy is none, three as at (3.194).
- Arrigo (2015), (2.155b): `+(x**2 + y**2)**2*T_y` for minus.

SymPy's Kamke test suite (against Schwarz): 6.12 has an extra -y, 6.162 `y**2` for `y**3`,
7.10 `-3*y'**2` for `-3*y''**2`; 6.171 has d x where Schwarz prints d (both without symmetries).

Articles:

- Gabel, Quax, Gavves (2024), table A1: equations 13, 20 and 21, the printed generators do not
  solve the determining equations.
- Ko, Kim, Lee, arXiv:2410.21853v2, appendix D.3: the nKdV generator e<sup>t/t0</sup> d/dt for e<sup>-t/t0</sup> d/dt.
- Basarab-Horwath, Gungor, Lahno, arXiv:0802.0367: σ misprinted on p. 48; 5.3-6, G garbled;
  5.3-7 labelled ⟨t d<sub>t</sub>, t u d<sub>u</sub>⟩, but t u d<sub>u</sub> is no symmetry.
- Hussain et al., Symmetry 17 (2025) 1717, (14): V1 and V6 do not solve the determining equations.
- Halder, Paliathanasis, Seshadri, Leach, arXiv:2006.00846, Section 3: Γ<sub>5a</sub> needs the sign of
  its d/du part changed; a scaling and two families are missing.
- Samina et al., Symmetry 17 (2025) 355, subcase 2.1.1: dimension 8, not 9 (Y6 - Y9 is in the principal algebra).
- Marquez, Bruzon, Symmetry 11 (2019) 840, case 6: `-(1 + e**(-f0))` for `-(1 - e**(-f0))`.
- Plaatjie, Symmetry 18 (2026) 1598, (6): seven generators, the algebra is infinite.
- Huang, Ivanova, math-ph/0702072, Table 4, case 7f: with f = e<sup>-2x+γe<sup>-x</sup></sup> the
  generators need -γ for γ.
- Huang, Zhou, arXiv:1101.4755: Table 1, case 3, t d/dt + x d/dx for x d/dx; Table 3, case 2*, -qν for
  -pν; case 5, t d/dt for (2p + q) t d/dt.
- Levi, Sekera, Winternitz, arXiv:1712.09811, (15): Ŷ2 = x d/dy for x d/dx (= d/dt in (17)).
- Levi, Sekera, Winternitz, arXiv:1712.09811, section 3: (30), k2 = k3 = 0, only d/dx (y d/dy - x d/dx
  does not leave k1 y'/y² invariant); (32), d/dx and y d/dy for k1 = 0, not k1 = 1; (34) is printed with
  3 y'y''/y for 3 y'y'''/y, and with it x d/dx - 4 y d/dy needs β = 0, the δ case has only d/dx; (35),
  α = β = δ = 0: x d/dx + 4 y d/dy for x d/dx + y d/dy; (36), α = γ = 0: x d/dx - y d/dy needs β = 0.
- Gervang, Luesink, arXiv:2408.07426, Table 6: the Hunter-Saxton algebra is infinite
  (F(t) d/dx + F'(t) d/du for every F), not four-dimensional; dispersive Hunter-Saxton: v1 has
  (u + 1) d/du for (u - 1) d/du.
- Abuloha, Aloqeili, Al-Dweik, Mahomed, arXiv:2602.13317: L4;6 (Tables 1 and 2), X4 = x d/dx + (2u + x²/2) d/du,
  printed with u d/dx; L6;2 (Table 2), X5 = (x² - u²) d/dx + 2xu d/du, printed with d/du twice.
- Ibragimov, Meleshko, Archives of ALGA vol. 4, p. 96, (4.97): y'' - 3y'²/y + y²(y² + 1) = 0 is called linearizable
  by a point transformation; Lie's test fails and the symmetry algebra has dimension 1 (y(y² + 1) would give 8).

[↑ Contents](#contents)



## Reproduction

    benchmarks/tool-comparison/refresh.sh      # everything below, about 8.7 hours at 3 processes
    benchmarks/tool-comparison/refresh-181.sh  # new entries (only-181.txt) and delierium's runs, about 4 hours
    benchmarks/tool-comparison/pipeline.sh     # all tools
    benchmarks/tool-comparison/rerun.sh        # the stages repeated after the fix
    benchmarks/tool-comparison/extras-update.sh  # sympy-extras fbca643a
    benchmarks/tool-comparison/add-entries.sh NAMES  # only new entries, merged by name
    uv run python benchmarks/tool-comparison/report.py > BENCHMARK.md

The tools need local installations: REDUCE (with LIEPDE and SPDE; ReLie and DIMSYM from
their authors), Mathematica with MathLie, Maxima with symmgrp2020, CoCoA 5, Singular, GAP;
SymPy and DifferentialAlgebra come from PyPI, sympy-extras from its git repository
(`uv run --with ...`).

[↑ Contents](#contents)


