# LIEPDE (REDUCE): the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#liepde-reduce), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Entries that differ (75)

### Arbitrary function of an expression (41)

An arbitrary function of an expression (f(y/x), f(x y' - y), ...): LIEPDE takes it as an opaque operator of the variables, without the chain rule, and its splitting by the jet variables is too strong.

<details><summary>The 41 entries</summary>


| entry | equation | dimension | result |
|---|---|---:|---|
| EqWorld ODE 3.4 | $y'' - f(a y + b x + c) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.5 | $y'' - f(a x^{2} + b x + c + y) = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.6 | $y'' - f(y/x)/x = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.7 | $y'' - f(y/x)/x^{3} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.8 | $y'' - f(y/\sqrt{x})/x^{3/2} = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.9 | $-x^{k - 2} f(y/x^{k}) + y'' = 0$ | 1 | dimension 0 |
| EqWorld ODE 3.10 | $y'' - y f(x^{n} y^{m})/x^{2} = 0$ | 1 | dimension 0 |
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
| CRC 2, 9.3.1, glacier case 2 | $-(H^{2} Φ(H ((A \sqrt{x})_{x} + H_{x})))_{x} - C + H_{t} = 0$ | 2 | dimension 1. Missing: (2 x, t, H) |
| CRC 2, 9.3.1, glacier case 2, A = 0 | $-(H^{2} Φ(H ((0)_{x} + H_{x})))_{x} - C + H_{t} = 0$ | 3 | dimension 2. Missing: (2 x, t, H) |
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
| Cherniha-Davydovych-King Table 1, case 3 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{a} e^{v}) + u_{t} = 0,\quad u^{c - k} G(u^{a} e^{v}) + v_{xx} = 0$ | 3 | dimension 2. Missing: (x (c - k), 2 c t, -2 u, 2 a) |
| Cherniha-Davydovych-King Table 1, case 4 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{b} v) + u_{t} = 0,\quad u^{c - k} v G(u^{b} v) + v_{xx} = 0$ | 3 | dimension 2. Missing: (x (c - k), 2 c t, -2 u, 2 b v) |
| Cherniha-Davydovych-King Table 1, case 8 | $-(u_{x}/u^{4/3})_{x} - u F(u v^{3}) + u_{t} = 0,\quad u G(u v^{3}) + v_{xx} = 0$ | 4 | dimension 2. Missing: (2 x, 0, -3 u, v), (x<sup>2</sup>, 0, -3 u x, v x) |
| Cherniha-Davydovych-King Table 1, case 10 | $-(u_{x} e^{u})_{x} + u_{t} - F(a u + v) e^{u (c + 1)} = 0,\quad v_{xx} + G(a u + v) e^{c u} = 0$ | 3 | dimension 2. Missing: (c x, t (2 c + 2), -2, 2 a) |
| Cherniha-Davydovych-King Table 1, case 11 | $-(u_{x} e^{u})_{x} + u_{t} - F(v e^{b u}) e^{u (c + 1)} = 0,\quad v G(v e^{b u}) e^{c u} + v_{xx} = 0$ | 3 | dimension 2. Missing: (c x, t (2 c + 2), -2, 2 b v) |

</details>

### Fractional powers missed by CRACK (17)

CRACK (used by LIEPDE) misses generators with fractional powers of the dependent variable or of a derivative; DIMSYM finds them with the same input.

<details><summary>The 17 entries</summary>


| entry | equation | dimension | result | note |
|---|---|---|---|---|
| Hydon Example 5.8 | $-y'''^{4/3} + y'''' = 0$ | 5 | dimension 4. Missing: (x, 0) | The scaling x d/dx is missing. |
| CRC 1, 10.5 | $-(u_{x}/u^{4/3})_{x} - a u^{n} + u_{t} = 0$ | 3 | dimension 2. Missing: (x (n + 1/3), t (2 n - 2), -2 u) | The generators with u<sup>-4/3</sup> are missing. |
| CRC 1, 10.5 | $-(u_{x}/u^{4/3})_{x} - d u + u_{t} = 0$ | 5 | dimension 2. Missing: (-2 x/3, 0, u), (0, e<sup>4 d t/3</sup>, d u e<sup>4 d t/3</sup>), (-x<sup>2</sup>, 0, 3 u x) | The generators with u<sup>-4/3</sup> are missing. |
| Kamke 6.157 | $3 y y'' - 5 y'^{2} = 0$ | 8 | dimension 7. Not closed | X y<sup>5/3</sup> d/dy is missing. |
| Kamke 7.8 | $4 y^{2} y''' - 18 y y' y'' + 15 y'^{3} = 0$ | 7 | dimension 4 | Y = v<sup>-2</sup> gives v''' = 0; the generators with y<sup>3/2</sup> are missing. |
| Kamke 7.9 | $9 y^{2} y''' - 45 y y' y'' + 40 y'^{3} = 0$ | 7 | dimension 4 | The generators with y<sup>5/3</sup> are missing. |
| CRC 2, 8.16.1 (8.389) | $-c (u_{t}^{2} - u_{x}^{2} - u_{y}^{2})^{3/2} - u_{t}^{2} u_{tt} + 2 u_{t} u_{tx} u_{x} + 2 u_{t} u_{ty} u_{y} - u_{x}^{2} u_{xx} - 2 u_{x} u_{xy} u_{y} - u_{y}^{2} u_{yy} + (u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) (u_{tt} - u_{xx} - u_{yy}) = 0$ | infinite | dimension 7. Missing: (0, 0, 0, u<sup>2</sup>), (u, 0, 0, 0), (0, u<sup>2</sup>, 0, 0), (0, u y, -u x, 0) | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| CRC 3, 8.2.2, L3;7 | $-C (y'^{2} + 1)^{3/2} e^{b \arctan(y')} + y'' = 0$ | 3 | dimension 2. Missing: (b x + y, b y - x) | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| CRC 3, 8.2.2, L3;8 II | $-C (y'^{2} + 1)^{3/2} + x y'' - y'^{3} - y' = 0$ | 3 | dimension 2. Missing: (2 x y, -x<sup>2</sup> + y<sup>2</sup>) | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| CRC 3, 8.2.2, L3;8 III | $-C (1 - y'^{2})^{3/2} + x y'' + y'^{3} - y' = 0$ | 3 | dimension 2. Missing: (2 x y, x<sup>2</sup> + y<sup>2</sup>) | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| CRC 3, 8.2.2, L3;9 | $-C ((y'^{2} + (-x y' + y)^{2} + 1)/(x^{2} + y^{2} + 1))^{3/2} + y'' = 0$ | 3 | dimension 0 | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| CRC 3, 8.2.2, L3;8 III (Lie) | $y'' + (2 C y'^{3/2} + 2 y'^{2} + 2 y')/(x - y) = 0$ | 3 | dimension 2. Missing: (x<sup>2</sup>, y<sup>2</sup>) | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| CRC 3, 8.3.3, L4;5 II | $-C (2 x y'' + y')^{3/2}/(x^{2} \sqrt{y'}) + y''' - 3 y''^{2}/y' = 0$ | 4 | dimension 2. Missing: (2 x y, y<sup>2</sup>), (x, 0) | A power (...)<sup>3/2</sup> of the derivatives; ReLie, also with CRACK, finds the generators too. |
| Nucci, Sanchini (45): linearizable third order equation | $-c^{2} u' + u''' - 9 u' u''/(2 u) + 15 u'^{3}/(4 u^{2}) = 0$ | 7 | dimension 4. Missing: (0, u<sup>3/2</sup> e<sup>c t</sup>), (0, u<sup>3/2</sup> e<sup>-c t</sup>), (0, u<sup>3/2</sup>) | The generators with u<sup>3/2</sup> are missing (u = 4 v<sup>-2</sup> linearizes it, as in Kamke 7.8). |
| Bluman-Kumei Exercise 4.3-10 | $-2 (\sqrt{v})_{xx}/\sqrt{v} + u_{t} + u_{x}^{2}/2 + 2 v - 2 x = 0,\quad (u_{x} v)_{x} + v_{t} = 0$ | 5 | dimension 4. Missing: (3 t<sup>2</sup> + x, 2 t, 2 t<sup>3</sup> + 6 t x, -2 v) | Sqrt(v) in the equation; the generator with t<sup>3</sup> is missing. |
| Popovych, Ivanova 3.6g | $-(u_{x}/u^{3/2})_{x} + u_{t}/x - u_{x} = 0$ | 4 | dimension 2. Missing: (3 x, 0, -2 u), (x<sup>2</sup> e<sup>t</sup>, 0, -2 u x e<sup>t</sup>) | The scaling 3 x d/dx - 2 u d/du and x<sup>2</sup> e<sup>t</sup> (d/dx - 2 u/x d/du) are missing. |
| Gungor Example 3.8, E(2) | $-c y''^{3}/(y'^{2} + 1)^{3/2} - 3 y' y''^{2} + y''' (y'^{2} + 1) = 0$ | 3 | dimension 2. Missing: (-y, x) | The rotation -y d/dx + x d/dy is missing. |

</details>

### abs() from REDUCE's simplification (5)

REDUCE simplifies the power of a product with a fractional exponent in the input to an expression with abs(u1); abs breaks the scalings, and LIEPDE finds only those that survive it.


| entry | equation | dimension | result |
|---|---|---:|---|
| BGL 5.3-4: sl(2) + <d<sub>t</sub>, u d<sub>u</sub>> | $-f_{0} (-9 u_{x} u_{xx}/u^{7} + 12 u_{x}^{3}/u^{8})/(u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{3/2} - f_{0} u_{xxx}/(u^{6} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{3/2}) - g0 u + u_{t} = 0$ | 5 | dimension 3. Missing: (2 x, 0, -u), (-x<sup>2</sup>, 0, u x), (0, 0, u) |
| BGL 5.3-5: sl(2) + <d<sub>t</sub>, t d<sub>t</sub> + c u d<sub>u</sub>> | $-f_{0} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{(1 - 6 c)/(4 c)} (-9 u_{x} u_{xx}/u^{7} + 12 u_{x}^{3}/u^{8}) - f_{0} u_{xxx} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{(1 - 6 c)/(4 c)}/u^{6} - g0 u (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{1/(4 c)} + u_{t} = 0$ | 5 | dimension 3. Missing: (2 x, 0, -u), (-x<sup>2</sup>, 0, u x), (0, t, c u) |
| BGL 5.3-6: sl(2) + <t u d<sub>u</sub>, -t d<sub>t</sub>> | $-f_{0} u_{xxx}/(t u^{6} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{3/2}) + u_{t} - (f_{0} (-9 u_{x} u_{xx}/u^{7} + 12 u_{x}^{3}/u^{8})/(u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{3/2} + u (g0 - \log(u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})/4))/t = 0$ | 5 | dimension 2. Missing: (2 x, 0, -u), (-x<sup>2</sup>, 0, u x), (0, 0, t u) |
| BGL 5.3-7: sl(2) + <t d<sub>t</sub>, u d<sub>u</sub>> | $-f_{0} u_{xxx}/(t u^{6} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{3/2}) + u_{t} - (f_{0} (-9 u_{x} u_{xx}/u^{7} + 12 u_{x}^{3}/u^{8})/(u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{3/2} + g0 u)/t = 0$ | 5 | dimension 3. Missing: (2 x, 0, -u), (-x<sup>2</sup>, 0, u x), (0, 0, u) |
| Gungor Example 4.5, sphere | $-ν (y'^{2}/\sin(y)^{2} + 1)^{3/2} \sin(y)^{2} - 2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 3 | dimension 1. Missing: (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |

### Rational generators missed by CRACK (3)

LIEPDE's solver CRACK does not find all rational generators; DIMSYM, with the same input, finds them.


| entry | equation | dimension | result |
|---|---|---:|---|
| Bluman-Anco (3.413) | $y'' - (y'^{2} + 1) (2 x y' - 2 y)/(x^{2} + y^{2}) = 0$ | 8 | dimension 7. Not closed |
| Kamke 6.186 | $-12 x^{2} y y' + 3 x y^{2} + y y'' (8 - 8 x^{3}) - y'^{2} (4 - 4 x^{3}) = 0$ | 8 | dimension 6 |
| Kamke 6.195 | $y'' (x^{2} + y^{2}) - (2 y'^{2} + 2) (x y' - y) = 0$ | 8 | dimension 7. Not closed |

### Same span, not recognized by delierium (3)

LIEPDE gives e<sup>b x</sup> and e<sup>-b x</sup>, the source cosh(b x) and sinh(b x): the same span, but delierium's span check (LieAlgebra._coordinates_of) does not rewrite the hyperbolic functions as exponentials (#202).


| entry | equation | dimension | result |
|---|---|---:|---|
| Lahno, Zhdanov, Magda I.1 | $b^{2} u \log(u) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u cosh(b x)), (0, 0, u sinh(b x)) |
| Lahno, Zhdanov, Magda I.6 | $-u (1 - b^{2}) \log(u) + u_{tt} - 2 u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u e<sup>-x</sup> cosh(b x)), (0, 0, u e<sup>-x</sup> sinh(b x)) |
| Lahno, Zhdanov, Magda III.4 | $b^{2} u \log(u) - k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u cosh(b x)), (0, 0, u sinh(b x)) |

### Trigonometric functions of the dependent variables (2)

sin, cos or cot of a dependent variable in the equation; LIEPDE splits the determining equations by them as independent functions (without sin<sup>2</sup> + cos<sup>2</sup> = 1) and loses the rotations.


| entry | equation | dimension | result |
|---|---|---:|---|
| CRC 2, 18.1 case 1.4 | $-J ph_{t} th_{t} \sin(2 th) - J ph_{tt} \sin(th)^{2} - b ph_{t} \sin(th)^{2} + ph_{x} th_{x} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th) + ph_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(th)^{2} = 0,\quad J ph_{t}^{2} \sin(2 th)/2 - J th_{tt} - b th_{t} - ph_{x}^{2} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) = 0$ | 5 | dimension 3. Missing: (0, 0, cos(ph), -sin(ph) cos(th)/sin(th)), (0, 0, sin(ph), cos(ph) cos(th)/sin(th)) |
| CRC 2, 18.1 case 2.3 | $-b ph_{t} \sin(th)^{2} + ph_{x} th_{x} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th) + ph_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(th)^{2} = 0,\quad -b th_{t} - ph_{x}^{2} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) = 0$ | 6 | dimension 4. Missing: (0, 0, cos(ph), -sin(ph) cos(th)/sin(th)), (0, 0, sin(ph), cos(ph) cos(th)/sin(th)) |

### Trigonometric functions taken as independent (1)

The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). LIEPDE splits the determining equations by them as independent functions (DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without cot = cos/sin and sin<sup>2</sup> + cos<sup>2</sup> = 1, so its conditions are too strong; the equation is linearizable, dimension 8.


| entry | equation | dimension | result |
|---|---|---:|---|
| Bluman-Anco Exercise 3.5-3 | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 1 |

### Infinite part of a linear PDE lost (1)

For a linear PDE the generators φ d/du, φ any solution of the equation, make the algebra infinite; LIEPDE returns the finite part only.


| entry | equation | dimension | result |
|---|---|---|---|
| PINNacle HeatND | $-u_{t} + u_{x1x1} + u_{x2x2} + u_{x3x3} + u_{x4x4} + u_{x5x5}/5 - (x1^{2}/5 + x2^{2}/5 + x3^{2}/5 + x4^{2}/5 + x5^{2}/5) e^{t + x1^{2}/2 + x2^{2}/2 + x3^{2}/2 + x4^{2}/2 + x5^{2}/2} = 0$ | infinite | dimension 8 |

### Linearizable ODE, no symmetry found (1)

Linearizable (u = int e<sup>-int f dy</sup> dy gives u'' = g(x) u'); LIEPDE finds no symmetry, ReLie (also CRACK) the right dimension; not traced further.


| entry | equation | dimension | result |
|---|---|---:|---|
| EqWorld ODE 3.47 | $-y'^{2} f(y) - y' g(x) + y'' = 0$ | 8 | dimension 0 |

### Fractional power (u + a)**(-1/3) (1)

LIEPDE multiplies the equation out with (u + a)<sup>17/3</sup> and finds only the translations; ReLie, also with CRACK, finds all six generators.


| entry | equation | dimension | result |
|---|---|---:|---|
| Bruzon, Garrido, Recio (6) | $(f2 u - h1 s^{2}/(a + u)^{1/3})_{x} + (g1 u)_{xxx} + (h1/(a + u)^{1/3})_{xyy} + u_{t} = 0$ | 6 | dimension 3. Missing: (-4 t, -8 f2 t/3 - 4 x/3, 0, -2 a - 2 u), (0, 0, e<sup>2 s y</sup>, -3 s (a + u) e<sup>2 s y</sup>), (0, 0, e<sup>-2 s y</sup>, 3 s (a + u) e<sup>-2 s y</sup>) |
