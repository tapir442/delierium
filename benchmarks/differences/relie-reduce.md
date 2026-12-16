# ReLie (REDUCE): the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#relie-reduce), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Entries that differ (59)

### Arbitrary function of an expression (41)

An arbitrary function of an expression (f(y/x), f(x y' - y), ...): ReLie takes it as an opaque operator of the variables, without the chain rule, and its splitting by the jet variables is too strong.

<details><summary>The 41 entries</summary>


| entry | equation | dimension | result |
|---|---|---:|---|
| Olver 2.62 | $u'' x^{2} - H(-u + u' x) = 0$ | 2 | dimension 0 |
| Cherniha-Davydovych-King Table 1, case 3 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{a} e^{v}) + u_{t} = 0,\quad u^{c - k} G(u^{a} e^{v}) + v_{xx} = 0$ | 3 | dimension 2. Missing: (x (c - k), 2 c t, -2 u, 2 a) |
| Cherniha-Davydovych-King Table 1, case 4 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{b} v) + u_{t} = 0,\quad u^{c - k} v G(u^{b} v) + v_{xx} = 0$ | 3 | dimension 2. Missing: (x (c - k), 2 c t, -2 u, 2 b v) |
| Cherniha-Davydovych-King Table 1, case 8 | $-(u_{x}/u^{4/3})_{x} - u F(u v^{3}) + u_{t} = 0,\quad u G(u v^{3}) + v_{xx} = 0$ | 4 | dimension 2. Missing: (2 x, 0, -3 u, v), (x<sup>2</sup>, 0, -3 u x, v x) |
| Cherniha-Davydovych-King Table 1, case 10 | $-(u_{x} e^{u})_{x} + u_{t} - F(a u + v) e^{u (c + 1)} = 0,\quad v_{xx} + G(a u + v) e^{c u} = 0$ | 3 | dimension 2. Missing: (c x, t (2 c + 2), -2, 2 a) |
| Cherniha-Davydovych-King Table 1, case 11 | $-(u_{x} e^{u})_{x} + u_{t} - F(v e^{b u}) e^{u (c + 1)} = 0,\quad v G(v e^{b u}) e^{c u} + v_{xx} = 0$ | 3 | dimension 2. Missing: (c x, t (2 c + 2), -2, 2 b v) |
| EqWorld ODE 3.4 | $y'' - f(a y + b x + c) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.5 | $y'' - f(a x^{2} + b x + c + y) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.6 | $y'' - f(y/x)/x = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.7 | $y'' - f(y/x)/x^{3} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.8 | $y'' - f(y/\sqrt{x})/x^{3/2} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.9 | $-x^{k - 2} f(y/x^{k}) + y'' = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.10 | $y'' - y f(x^{n} y^{m})/x^{2} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.11 | $y'' - f(y/\sqrt{a x^{2} + b x + c})/(a x^{2} + b x + c)^{3/2} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.12 | $y'' - f(y e^{a x}) e^{-a x} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.13 | $-y f(y^{m} e^{a x}) + y'' = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.14 | $y'' - f(x^{n} e^{a y})/x^{2} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.15 | $-ψ''(x) y/ψ(x) + y'' - f(y/ψ(x))/ψ(x)^{3} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.29 | $x y'' - x^{n - 1} f(x^{n} y) + y' (n + 1) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.31 | $a y' + y'' - f(y e^{a x}) e^{a x} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.32 | $x y'' - y' f(x^{n} e^{a y}) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.33 | $x^{2} y'' + x y' - f(x^{n} e^{a y}) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.48 | $y'' - f(x) g(x y' - y) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.49 | $y'' - y f(x y'/y)/x^{2} = 0$ | 2 | dimension 0 |
| EqWorld ODE 3.50 | $g'(x) y'/2 + y'' g(x) - f(y) h(y' √(g(x))) = 0$ | 1 | dimension 0 |
| CRC 2, 8.16.1 (8.385) | $b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) - f(u_{t}^{2} - u_{x}^{2} - u_{y}^{2})/u = 0$ | 7 | dimension 4. Missing: (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0) |
| CRC 2, 8.16.1 (8.386) | $b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) - f(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) = 0$ | 7 | dimension 4. Missing: (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0) |
| CRC 2, 8.16.1 (8.390) | $u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy} + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) = 0$ | 8 | dimension 5. Missing: (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0) |
| CRC 3, 8.3.3, L2;2 I | $-y''^{2} f(y', x y'') + y''' = 0$ | 2 | dimension 1. Missing: (x, y) |
| CRC 3, 8.3.3, L2;2 II | $-y' f(x, y''/y') + y''' = 0$ | 2 | dimension 1. Missing: (0, y) |
| CRC 3, 8.3.3, L3;3 I | $-y''^{2} f(y'' e^{y'}) + y''' = 0$ | 3 | dimension 2. Missing: (x, x + y) |
| CRC 3, 8.3.3, L3;3 II | $-y'' f(e^{x}/y'') + y''' = 0$ | 3 | dimension 2. Missing: (1, y) |
| CRC 3, 8.3.3, L3;4 I | $-y''^{3/2} f(y''/y'^{2}) + y''' = 0$ | 3 | dimension 2. Missing: (x, 0) |
| CRC 3, 8.3.3, L3;4 II | $-y''^{2} f(x y'') + y''' = 0$ | 3 | dimension 2. Missing: (x, y) |
| CRC 3, 8.3.3, L3;6 I | $-y''^{(a - 3)/(a - 2)} f(y'^{a - 2} y''^{1 - a}) + y''' = 0$ | 3 | dimension 2. Missing: (x, a y) |
| CRC 3, 8.3.3, L3;6 II | $-y''^{(2 - 3 a)/(1 - 2 a)} f(x^{1 - 2 a} y''^{1 - a}) + y''' = 0$ | 3 | dimension 2. Missing: (x (1 - a), y) |
| CRC 3, 8.3.3, L3;7 I | $-y''^{2} (3 y' + f(y'' e^{-b \arctan(y')}/(y'^{2} + 1)^{3/2}))/(y'^{2} + 1) + y''' = 0$ | 3 | dimension 2. Missing: (b x + y, b y - x) |
| CRC 3, 8.3.3, L3;7 II | $-y'' (-3 x + f(y'' (x^{2} + 1)^{3/2} e^{-b \arctan(x)}))/(x^{2} + 1) + y''' = 0$ | 3 | dimension 2. Missing: (x<sup>2</sup> + 1, y (b + x)) |
| CRC 3, 8.3.3, L3;8 I | $y''' - 3 y''^{2}/y' - y'^{4} f((2 x y'' + y')/y'^{3})/x^{2} = 0$ | 3 | dimension 1. Missing: (x, y), (2 x y, y<sup>2</sup>) |
| CRC 3, 8.3.3, L3;8 II | $-3 y' y''^{2}/(y'^{2} + 1) + y''' - (y'^{2} + 1)^{2} f((x y'' - y'^{3} - y')/(y'^{2} + 1)^{3/2})/x^{2} = 0$ | 3 | dimension 1. Missing: (x, y), (2 x y, -x<sup>2</sup> + y<sup>2</sup>) |
| CRC 3, 8.3.3, L3;8 III | $-3 y' y''^{2}/(y'^{2} - 1) + y''' - (y'^{2} - 1)^{2} f((x y'' + y'^{3} - y')/(1 - y'^{2})^{3/2})/x^{2} = 0$ | 3 | dimension 1. Missing: (x, y), (2 x y, x<sup>2</sup> + y<sup>2</sup>) |

</details>

### Not traced (8)

| entry | equation | dimension | result |
|---|---|---:|---|
| Ndogmo (3.14a) ii, θ = 2, A = tan(x) | $-μ e^{y} - y' \tan(x) + y'' - 2 = 0$ | 2 | dimension 0 |
| Stephani (8.11) | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 2. Missing: (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |
| Stephani Exercise 8.4.2 | $3 y y'' - 5 y'^{2} = 0$ | 8 | dimension 7. Not closed |
| Stephani Exercise 9.6.4 | $4 y^{2} y''' - 18 y y' y'' + 15 y'^{3} = 0$ | 7 | dimension 4 |
| Polyanin-Zaitsev 2.6.1.42 | $-A x^{n + 1}/y^{4} + x y'' - y' (n/3 - 1/3) = 0$ | 2 | dimension 1. Missing: (x<sup>n/3 + 5/3</sup>, x<sup>n/3 + 2/3</sup> y (n/3 + 2/3)) |
| Polyanin-Zaitsev 2.6.1.37 | $-A x^{n + 1}/y^{5/2} + x y'' - y' (2 n/3 + 1/3) = 0$ | 2 | dimension 1. Missing: (x<sup>2 n/3 + 7/3</sup>, x<sup>2 n/3 + 4/3</sup> y (2 n/3 + 4/3)) |
| Polyanin-Zaitsev 2.4.2.71 | $-A y^{2}/x^{20/7} - B/x^{12/7} + y'' = 0$ | 1 | dimension 0 |
| Polyanin-Zaitsev 2.6.2.60 | $y'^{3} (-A/y^{12/7} - B x^{2}/y^{20/7}) + y'' = 0$ | 1 | dimension 0 |

### Fractional powers missed by CRACK (5)

CRACK (used by ReLie) misses generators with fractional powers of the dependent variable or of a derivative; DIMSYM finds them with the same input.


| entry | equation | dimension | result | note |
|---|---|---:|---|---|
| Bluman-Kumei Exercise 4.3-10 | $-2 (\sqrt{v})_{xx}/\sqrt{v} + u_{t} + u_{x}^{2}/2 + 2 v - 2 x = 0,\quad (u_{x} v)_{x} + v_{t} = 0$ | 5 | dimension 4. Missing: (3 t<sup>2</sup> + x, 2 t, 2 t<sup>3</sup> + 6 t x, -2 v) | Sqrt(v) in the equation; the generator with t<sup>3</sup> is missing. |
| Kamke 6.157 | $3 y y'' - 5 y'^{2} = 0$ | 8 | dimension 7. Not closed | X y<sup>5/3</sup> d/dy is missing. |
| Kamke 7.8 | $4 y^{2} y''' - 18 y y' y'' + 15 y'^{3} = 0$ | 7 | dimension 4 | Y = v<sup>-2</sup> gives v''' = 0; the generators with y<sup>3/2</sup> are missing. |
| Kamke 7.9 | $9 y^{2} y''' - 45 y y' y'' + 40 y'^{3} = 0$ | 7 | dimension 4 | The generators with y<sup>5/3</sup> are missing. |
| Nucci, Sanchini (45): linearizable third order equation | $-c^{2} u' + u''' - 9 u' u''/(2 u) + 15 u'^{3}/(4 u^{2}) = 0$ | 7 | dimension 4. Missing: (0, u<sup>3/2</sup> e<sup>c t</sup>), (0, u<sup>3/2</sup> e<sup>-c t</sup>), (0, u<sup>3/2</sup>) | The generators with u<sup>3/2</sup> are missing (u = 4 v<sup>-2</sup> linearizes it, as in Kamke 7.8). |

### Trigonometric functions taken as independent (1)

The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). ReLie splits the determining equations by them as independent functions (DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without cot = cos/sin and sin<sup>2</sup> + cos<sup>2</sup> = 1, so its conditions are too strong; the equation is linearizable, dimension 8.


| entry | equation | dimension | result |
|---|---|---:|---|
| Bluman-Anco Exercise 3.5-3 | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 2 |

### Free functions with too many arguments (1)

ReLie takes the arguments of its free functions from REDUCE's global list after CRACK (fargs), which still has the variables CRACK started with: it returns f<sub>1</sub>(x, t), i.e. infinitely many generators; with f<sub>1</sub> = f<sub>1</sub>(x) its own condition gives the 5.


| entry | equation | dimension | result |
|---|---|---:|---|
| Gabel et al. 7 | $u_{t} - \arctan(u_{xx}) = 0$ | 5 | dimension infinite |

### Rational generators missed by CRACK (1)

ReLie's solver CRACK does not find all rational generators; DIMSYM, with the same input, finds them.


| entry | equation | dimension | result |
|---|---|---:|---|
| Kamke 6.186 | $-12 x^{2} y y' + 3 x y^{2} + y y'' (8 - 8 x^{3}) - y'^{2} (4 - 4 x^{3}) = 0$ | 8 | dimension 6 |

### Trigonometric functions of the dependent variables (1)

sin, cos or cot of a dependent variable in the equation; ReLie splits the determining equations by them as independent functions (without sin<sup>2</sup> + cos<sup>2</sup> = 1) and loses the rotations.


| entry | equation | dimension | result |
|---|---|---:|---|
| Gungor Example 4.5, sphere | $-ν (y'^{2}/\sin(y)^{2} + 1)^{3/2} \sin(y)^{2} - 2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 3 | dimension 1. Missing: (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |

### Same span, not recognized by delierium (1)

ReLie gives e<sup>b x</sup> and e<sup>-b x</sup>, the source cosh(b x) and sinh(b x): the same span, but delierium's span check (LieAlgebra._coordinates_of) does not rewrite the hyperbolic functions as exponentials (#202).


| entry | equation | dimension | result |
|---|---|---:|---|
| Gandarias, Venero, Ramirez u<sub>t</sub> = (u<sup>n</sup>)<sub>xx</sub> + C/(x + lam) (u<sup>n</sup>)<sub>x</sub>, C = (3 n + 1)/(n + 1) | $-(u^{n})_{x} (3 n + 1)/((lam + x) (n + 1)) - (u^{n})_{xx} + u_{t} = 0$ | 4 | ((lam + x)<sup>(1 - n)/(n + 1)</sup>, 0, -2 u/((lam + x)<sup>2 n/(n + 1)</sup> (n + 1))) |
