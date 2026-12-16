# MathLie (Mathematica): the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#mathlie-mathematica), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Entries that differ (99)

### Determining equations not solved completely (45)

MathLie does not solve the determining equations completely; the generators it returns are correct.

<details><summary>The 45 entries</summary>


| entry | equation | dimension | result |
|---|---|---|---|
| Schwarz Example 5.33 | $x^{5} y^{6} y' y''' - 3 x^{5} y^{6} y''^{2} + 6 x^{5} y^{5} y'^{2} y'' - 6 x^{5} y^{4} y'^{4} + 3 x^{4} y^{6} y' y'' - 6 x^{4} y^{5} y'^{3} + 2 x^{3} y^{4} y'^{2} y'' - 4 x^{3} y^{3} y'^{4} - y'^{5} = 0$ | 3 | dimension 0 |
| Kamke 6.170 | $a y y' + x y y'' + x y'^{2} + f(x) = 0$ | 8 | dimension 6 |
| Kamke 6.173 | $a y y' + x y y'' + 2 x y'^{2} = 0$ | 8 | dimension 6 |
| Kamke 6.182 | $a (x y' - y)^{2} + x^{2} y'' (x - y) = 0$ | 8 | dimension 3 |
| Kamke 6.184 | $a x^{2} y y'' + b x^{2} y'^{2} + c x y y' + d y^{2} = 0$ | 8 | dimension 2 |
| Kamke 6.206 | $-x y' (a^{2} - y^{2}) + y y'^{2} (a^{2} - x^{2}) + y'' (a^{2} - x^{2}) (a^{2} - y^{2}) = 0$ | 8 | dimension 2 |
| EqWorld ODE 3.38 | $a y'^{2} + y^{2} g(x) + y y' f(x) + y y'' = 0$ | 8 | dimension 4 |
| CRC 3, 8.2.2, L3;7 | $-C (y'^{2} + 1)^{3/2} e^{b \arctan(y')} + y'' = 0$ | 3 | dimension 2. Missing: (b x + y, b y - x) |
| Schwarz Example 5.45 | $-4 x y'^{5} + 4 y + y'^{4} (-16 x + 4 y) + y'^{3} (-24 x + 16 y) + y'^{2} (-16 x + 24 y) + y' (-4 x + 16 y) - y''^{2} (3 x + 3 y - 3/2) + y''' (y' + 1) (x + y - 1/2) = 0$ | 4 | dimension 0 |
| CRC 3, 8.2.2, L3;8 II | $-C (y'^{2} + 1)^{3/2} + x y'' - y'^{3} - y' = 0$ | 3 | dimension 2. Missing: (2 x y, -x<sup>2</sup> + y<sup>2</sup>) |
| CRC 3, 8.2.2, L3;8 III | $-C (1 - y'^{2})^{3/2} + x y'' + y'^{3} - y' = 0$ | 3 | dimension 2. Missing: (2 x y, x<sup>2</sup> + y<sup>2</sup>) |
| CRC 3, 8.2.2, L3;9 | $-C ((y'^{2} + (-x y' + y)^{2} + 1)/(x^{2} + y^{2} + 1))^{3/2} + y'' = 0$ | 3 | dimension 0 |
| CRC 3, 8.2.3 | $-a y'^{3} - b y'^{2} + x y'' - y' (1 + b^{2}/(3 a)) - b/(3 a) - b^{3}/(27 a^{2}) = 0$ | 8 | dimension 2 |
| CRC 3, 8.3.3, L4;5 I | $2 w^{2} y' + y''' - 3 y''^{2}/(2 y') = 0$ | 6 | dimension 4. Missing: (e<sup>2 w x</sup>, 0), (e<sup>-2 w x</sup>, 0) |
| Nucci, Sanchini (24), case A | $-a u (-a (2 a - c)/(3 a - 2 c) + c) + u' (-2 a (2 a - c)/(3 a - 2 c) + a + c) + u'' - u'^{2} (-a (2 a - c)/(3 a - 2 c) + 2 a)/(a u) + a c u^{2}/K = 0$ | 2 | dimension 1. Missing: (e<sup>t (a - c)</sup>, u (-2 a + 2 c) e<sup>t (a - c)</sup>) |
| Nucci, Sanchini (24), case B | $-2 c u (c - h) + u' (3 c - 2 h) + u'' - u'^{2} (4 c - h)/(2 c u) + 2 c^{2} u^{2}/K = 0$ | 2 | dimension 1. Missing: (e<sup>-c t</sup>, 2 c u e<sup>-c t</sup>) |
| Gungor Example 3.8, E(2) | $-c y''^{3}/(y'^{2} + 1)^{3/2} - 3 y' y''^{2} + y''' (y'^{2} + 1) = 0$ | 3 | dimension 2. Missing: (-y, x) |
| Gungor Example 3.8, nilpotent | $-c y'^{5} + y' y''' - 3 y''^{2} = 0$ | 7 | dimension 2. Missing: (y, 0) |
| Gungor Example 4.5, (85) | $y'' - (y'^{2} + 1) (c \sqrt{y'^{2} + 1} + 2 x y' - 2 y)/(x^{2} + y^{2} + 1) = 0$ | 3 | dimension 0 |
| Gungor Example 5.13 | $-a y'^{3} + x y'' - y' = 0$ | 8 | dimension 4 |
| Ndogmo (3.14a) ii, θ = 2, A = tan(x) | $-μ e^{y} - y' \tan(x) + y'' - 2 = 0$ | 2 | dimension 0 |
| Stephani (8.11) | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 1. Missing: (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |
| Polyanin-Zaitsev 2.6.1.42 | $-A x^{n + 1}/y^{4} + x y'' - y' (n/3 - 1/3) = 0$ | 2 | dimension 2. Missing: (x, y (n/5 + 2/5)), (x<sup>n/3 + 5/3</sup>, x<sup>n/3 + 2/3</sup> y (n/3 + 2/3)) |
| Polyanin-Zaitsev 2.6.1.9 | $-A x^{n + 1}/y^{5/3} + x y'' - y' (3 n/2 + 2) = 0$ | 2 | dimension 2. Missing: (x, y (3 n/8 + 3/4)), (x<sup>3 n/2 + 4</sup>, x<sup>3 n/2 + 3</sup> y (3 n/2 + 3)) |
| Polyanin-Zaitsev 2.6.1.7 | $-A/(x y) - k y' + x y'' = 0$ | 2 | dimension 2. Missing: (x, 0), (x<sup>k + 2</sup>, x<sup>k + 1</sup> y (k + 1)) |
| Polyanin-Zaitsev 2.6.1.12 | $-A x^{n + 1}/\sqrt{y} + x y'' - y' (-2 n - 5) = 0$ | 2 | dimension 2. Missing: (x, y (2 n/3 + 4/3)), (x<sup>-2 n - 3</sup>, x<sup>-2 n - 4</sup> y (-2 n - 4)) |
| Polyanin-Zaitsev 2.6.1.10 | $-A x^{n + 1} \sqrt{y} + x y'' - y' (-2 n/3 - 7/3) = 0$ | 2 | dimension 2. Missing: (x, y (2 n + 4)), (x<sup>-2 n/3 - 1/3</sup>, x<sup>-2 n/3 - 4/3</sup> y (-2 n/3 - 4/3)) |
| Polyanin-Zaitsev 2.6.1.32 | $-A x^{n + 1} y^{2} + x y'' - y' (-n/3 - 5/3) = 0$ | 2 | dimension 2. Missing: (x, y (-n - 2)), (x<sup>1/3 - n/3</sup>, x<sup>-n/3 - 2/3</sup> y (-n/3 - 2/3)) |
| Polyanin-Zaitsev 2.6.2.62 | $\sqrt{y'} (-A y - B x) + y'' = 0$ | 1 | dimension 0 |
| Polyanin-Zaitsev 2.6.2.61 | $y'^{5/2} (-A y - B x) + y'' = 0$ | 1 | dimension 0 |
| Zwillinger (82.13) | $y'' - (a y'^{3} + b y'^{2} + y' (1 + b^{2}/(3 a)) + b/(3 a) + b^{3}/(27 a^{2}))/x = 0$ | 8 | dimension 2 |
| Ibragimov-Meleshko (5.11) | $-x y'^{5} + y' y''' - 3 y''^{2} = 0$ | 5 | dimension 1. Missing: (x, 0), (e<sup>-y</sup>, 0), (e<sup>y/2</sup> cos(√3 y/2), 0), (e<sup>y/2</sup> sin(√3 y/2), 0) |
| Ibragimov, Selected Works I, Example 21.10 | $y'' - (a y'^{3} + b y'^{2} + y' (1 + b^{2}/(3 a)) + b/(3 a) + b^{3}/(27 a^{2}))/x = 0$ | 8 | dimension 2 |
| Ibragimov-Wessels-Ellis (2.1) | $C q/r^{2} + q'' = 0,\quad -C Q/r^{2} + Q'' = 0$ | 7 | dimension 7. Missing: (0, 0, r<sup>1/2 - √(4 C + 1)/2</sup>), (0, 0, r<sup>√(4 C + 1)/2 + 1/2</sup>) |
| Ibragimov-Meleshko-Suksern (4.6) | $y^{3} y'''' + y^{2} y' y''' (4 a - 4) + y^{2} y''^{2} (3 a - 3) + y y'^{2} y'' (a - 2) (6 a - 6) + y'^{4} (a - 3) (a - 2) (a - 1) = 0$ | 8 | dimension 3. Missing: (0, y<sup>1 - a</sup>), (0, x y<sup>1 - a</sup>), (0, x<sup>2</sup> y<sup>1 - a</sup>), (0, x<sup>3</sup> y<sup>1 - a</sup>), (a x<sup>2</sup>/3, x y) |
| Schwarz Example 5.40 | $-x^{8} y''^{3} - 6 x^{6} y''^{2} (2 x y' + y) - 64 x^{5} y'^{3} - 96 x^{4} y y'^{2} - 8 x^{2} y^{3} - y' (48 x^{3} y^{2} - 18/x^{2}) - y'' (48 x^{6} y'^{2} + 48 x^{5} y y' + 12 x^{4} y^{2} - 9/x) + y''' + 6 y/x^{3} = 0$ | 4 | dimension 2 |
| CRC 2, 18.1 case 1.6 | $-J ph_{t} th_{t} \sin(2 th) - J ph_{tt} \sin(th)^{2} + ph_{x} th_{x} (J c^{2} \sin(th)^{2} + J c^{2} \cos(th)^{2}) \sin(2 th) + ph_{xx} (J c^{2} \sin(th)^{2} + J c^{2} \cos(th)^{2}) \sin(th)^{2} = 0,\quad J ph_{t}^{2} \sin(2 th)/2 - J th_{tt} - ph_{x}^{2} (J c^{2} \sin(th)^{2} + J c^{2} \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (J c^{2} \sin(th)^{2} + J c^{2} \cos(th)^{2}) = 0$ | infinite | dimension 4 |
| Hydon Exercise 6.6 | $-y'^{3} (y^{2}/2 + 1) + y''' - 3 y''^{2}/(2 y') = 0$ | 6 | dimension 5 |
| Bluman-Anco Exercise 3.3-3 | $-a y'^{k} + y'' = 0$ | 3 | dimension 2 |
| Bluman-Kumei Exercise 3.3-3 | $-a y'^{n} + y'' = 0$ | 3 | dimension 2. Missing: (x (n - 1), y (n - 2)) |
| Bluman-Kumei Exercise 3.3-4 | $2 (lam y' (kap + y)^{ν})' + x y' = 0$ | 1 | dimension 0 |
| CRC 1, 10.10 | $-k0 u_{x}^{n} u_{xx} + τ0 u_{tt} + u_{t} = 0$ | 5 | dimension 4 |
| Kamke 3.42 | $x^{2} y''' - x y'' + y' (x^{2} + 1) = 0$ | 4 | dimension 2 |
| Kamke 3.45 | $x^{2} y''' + 3 x y + 4 x y'' + y' (x^{2} + 2) = 0$ | 4 | dimension 3 |
| Kamke 6.93 | $-a (x y' - y)^{2} + x^{3} y'' = 0$ | 8 | dimension 3 |

</details>

### Generators that depend on the parameters lost (40)

MathLie solves the determining equations for generic values of the parameters and misses the generators whose exponents or factors combine them.

<details><summary>The 40 entries</summary>


| entry | equation | dimension | result | note |
|---|---|---:|---|---|
| CRC 2, 9.3.1, glacier case 4 | $-(H^{2} (H ((A x^{1/(lam + 2)})_{x} + H_{x}))^{α})_{x} - C/H^{lam (α + 1)} + H_{t} = 0$ | 2 | dimension 1. Missing: (x (lam + 2), t (lam (α + 1) + 1), H) | Parameters: A, C, α, lam. |
| CRC 2, 9.3.1, glacier case 5 | $-(H^{2} (H ((A e^{x/B})_{x} + H_{x}))^{α})_{x} - C H^{2 α + 2} + H_{t} = 0$ | 2 | dimension 1. Missing: (B, t (-2 α - 1), H) | Parameters: A, B, C, α. |
| CRC 2, 9.3.1, glacier case 6 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} - C H^{2 α + 2} - H d/(2 α + 1) + H_{t} = 0$ | 3 | dimension 2. Missing: (0, e<sup>-d t</sup>/d, H e<sup>-d t</sup>/(2 α + 1)) | Parameters: C, α, d. |
| CRC 2, 9.3.1, glacier case 6, C = 0 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} - H d/(2 α + 1) + H_{t} = 0$ | 4 | dimension 2. Missing: (0, e<sup>-d t</sup>/d, H e<sup>-d t</sup>/(2 α + 1)), (x (2 α + 1), 0, H (α + 1)) | Parameters: α, d. |
| CRC 2, 9.3.1, glacier case 7 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} + H_{t} = 0$ | 4 | dimension 3. Missing: (x, t (α + 1), 0) | Parameters: α. |
| CRC 2, 9.3.1, glacier with slipping, case 2(i) | $-(H^{2} (H ((A x)_{x} + H_{x}))^{α} + H k (H ((A x)_{x} + H_{x}))^{α + 1})_{x} + H_{t} = 0$ | 3 | dimension 2. Missing: (x, -α t, H) | Parameters: A, α, k. |
| CRC 2, 9.3.1, glacier with slipping, case 2(ii) | $-(H^{2} (H ((0)_{x} + H_{x}))^{α} + H k (H ((0)_{x} + H_{x}))^{b})_{x} + H_{t} = 0$ | 3 | dimension 2. Missing: (x (-2 α + 2 b - 1), t (-2 α + b - 1), H (-α + b)) | Parameters: α, b, k. |
| CRC 2, 9.8, soil water III.2 | $-(u^{s} u_{x})_{x} - (u^{s} u_{z})_{z} - A u^{2 μ - s + 1} - C u^{μ} u_{z} + u_{t} = 0$ | 4 | dimension 3. Missing: (t (2 μ - s), x (μ - s), z (μ - s), -u) | Parameters: A, C, μ, s. |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - 1/w_{xx}^{1/3} = 0$ | 8 | dimension 6. Missing: (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>) | Parameters: ε. |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - \log(w_{xx}) = 0$ | 7 | dimension 4. Missing: (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>), (x, 0, -2 t/ε) | Parameters: ε. |
| Cherniha, Serov, Pliukhin, Table 1.6 | $-(u_{x} e^{n u})_{x} - l2 u_{x} e^{m u} - l3 e^{u (2 m - n)} + u_{t} = 0$ | 3 | dimension 2. Missing: (t (-4 m + 2 n), x (-2 m + 2 n), 2) | Parameters: l2, l3, m, n. |
| Timoshenko beam, damped, χ nonlinear, d<sup>2</sup> - 4 k ρ2 = -lam<sup>2</sup> | $-(φ_{x} + ψ)_{x} (d^{2} + lam^{2})/(4 ρ2) + φ_{tt} ρ1 = 0,\quad -χ'(ψ_{x}) + d ψ_{t} + ψ_{tt} ρ2 + (d^{2} + lam^{2}) (φ_{x} + ψ)/(4 ρ2) = 0$ | 8 | dimension 8. Missing: (0, 0, 0, e<sup>-d t/(2 ρ2)</sup> cos(lam t/(2 ρ2))), (0, 0, 0, e<sup>-d t/(2 ρ2)</sup> sin(lam t/(2 ρ2))) | Parameters: d, lam, ρ1, ρ2. |
| EqWorld first-order PDEs 3.2.1 | $a w_{x}^{2} + b w_{y}^{2} - c = 0$ | 10 | dimension 5. Missing: (0, b w/c, y), (a w/c, 0, x), (2 w x, 2 w y, w<sup>2</sup> + c y<sup>2</sup>/b + c x<sup>2</sup>/a), (a w<sup>2</sup>/(2 c) - a y<sup>2</sup>/(2 b) + x<sup>2</sup>/2, x y, w x), (x y, b w<sup>2</sup>/(2 c) + y<sup>2</sup>/2 - b x<sup>2</sup>/(2 a), w y) | Parameters: a, b, c. |
| EqWorld first-order PDEs 3.2.2 | $-a + 2 b y + w_{x}^{2} + w_{y}^{2} = 0$ | 3 | dimension 2. Missing: (2 b x, -a + 2 b y, 3 b w) | Parameters: a, b. |
| CRC 2, 13.3 | $-(u_{x} μ(lam))_{x} + u_{t} = 0,\quad lam_{t} - (u_{x}^{a} μ(lam) + 1) μ(lam)/μ'(lam(x, t)) = 0$ | 5 | dimension 3. Missing: (a x, 0, u (a - 2), 2 a μ(lam)/μ'(lam)), (0, e<sup>-t</sup>, 0, μ(lam) e<sup>-t</sup>/μ'(lam)) | Parameters: a. |
| CRC 1, 10.3 | $v_{t} - v_{xx} e^{n \arctan(v_{x})}/(v_{x}^{2} + 1) = 0$ | 5 | dimension 4. Missing: (v, n t, -x) | Parameters: n. |
| CRC 1, 10.10 | $-k0 u_{xx} e^{m u_{x}} + τ0 u_{tt} + u_{t} = 0$ | 5 | dimension 4. Missing: (m x, 0, m u + 2 x) | Parameters: k0, m, τ0. |
| CRC 1, 10.10 | $-k0 u_{x}^{n} u_{xx} + τ0 u_{tt} u_{x}^{l} + u_{t} = 0$ | 4 | dimension 3. Missing: (x (l + n), 2 l t, u (l + n + 2)) | Parameters: k0, l, n, τ0. |
| CRC 1, 10.10 | $-k0 u_{xx} e^{m u_{x}} + τ0 u_{tt} e^{l u_{x}} + u_{t} = 0$ | 4 | dimension 3. Missing: (x (l + m), 2 l t, u (l + m) + 2 x) | Parameters: k0, l, m, τ0. |
| CRC 1, 12.4 | $-k \log(w_{xx}) + w_{tt} = 0$ | 8 | dimension 7. Missing: (x, 0, -k t<sup>2</sup>) | Parameters: k. |
| Cherniha, King, Kovalenko 5 | $-e_{1} u^{k + 1} - e_{2} u + u_{t} - u_{x}^{k} u_{xx} = 0$ | 3 | dimension 2. Missing: (0, e<sup>-e<sub>2</sub> k t</sup>, e<sub>2</sub> u e<sup>-e<sub>2</sub> k t</sup>) | Parameters: e<sub>1</sub>, e<sub>2</sub>, k. |
| Cherniha, King, Kovalenko 10 | $-e_{2} u + u_{t} - u_{x}^{k} u_{xx} = 0$ | 5 | dimension 3. Missing: (0, e<sup>-e<sub>2</sub> k t</sup>, e<sub>2</sub> u e<sup>-e<sub>2</sub> k t</sup>), (0, 0, e<sup>e<sub>2</sub> t</sup>) | Parameters: e<sub>2</sub>, k. |
| AIMS 2026 I-(3) | $-(u^{1 - n} u_{x}^{n})_{x} - e_{2} u \log(u) + u_{t} = 0$ | 3 | dimension 2. Missing: (0, 0, u e<sup>e<sub>2</sub> t</sup>) | Parameters: e<sub>2</sub>, n. |
| AIMS 2026 I-(5) | $-(u^{1 - n} u_{x}^{n})_{x} - e_{2} u + u_{t} = 0$ | 4 | dimension 3. Missing: (x, t (n + 1), e<sub>2</sub> t u (n + 1)) | Parameters: e<sub>2</sub>, n. |
| AIMS 2026 II-(1) | $-(u_{x}^{n} e^{u})_{x} - e_{2} e^{q u} + u_{t} = 0$ | 3 | dimension 2. Missing: (x (1 - q)/(n + 1), -q t, 1) | Parameters: e<sub>2</sub>, n, q. |
| AIMS 2026 II-(2) | $-(u_{x}^{n} e^{u})_{x} - e_{2} e^{u} + e_{3} + u_{t} = 0$ | 3 | dimension 2. Missing: (0, e<sup>e<sub>3</sub> t</sup>, -e<sub>3</sub> e<sup>e<sub>3</sub> t</sup>) | Parameters: e<sub>2</sub>, e<sub>3</sub>, n. |
| Anco et al. | $-c (a + u)^{q} + κ p u_{x}^{p - 1} u_{xx} + u_{t} = 0$ | 3 | dimension 2. Missing: (x (p - q), t (1 - q) (p + 1), (a + u) (p + 1)) | Parameters: a, c, κ, p, q. |
| Anco et al. | $-c e^{q u} + κ p u_{x}^{p - 1} u_{xx} + u_{t} = 0$ | 3 | dimension 2. Missing: (q x, q t (p + 1), -p - 1) | Parameters: c, κ, p, q. |
| BGL 5.3-5: sl(2) + <d<sub>t</sub>, t d<sub>t</sub> + c u d<sub>u</sub>> | $-f_{0} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{(1 - 6 c)/(4 c)} (-9 u_{x} u_{xx}/u^{7} + 12 u_{x}^{3}/u^{8}) - f_{0} u_{xxx} (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{(1 - 6 c)/(4 c)}/u^{6} - g0 u (u_{xx}/u^{5} - 2 u_{x}^{2}/u^{6})^{1/(4 c)} + u_{t} = 0$ | 5 | dimension 4. Missing: (0, t, c u) | Parameters: c, f<sub>0</sub>, g0. |
| BGL A4.8 | $-κ u_{x} \log(u_{x}) - u u_{x} + u_{t} - u_{xxx}/u_{x}^{2} = 0$ | 4 | dimension 3. Missing: (x, t, κ) | Parameters: κ. |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 14 | $-δ u_{x}^{2 p} u_{xx} + u_{tt} - u_{x}^{q} = 0$ | 5 | dimension 4. Missing: (x (2 p - q + 1), t (p - q + 1), u (2 p - q + 2)) | Parameters: δ, p, q. |
| Lahno, Zhdanov, Magda I.5 | $-u (b^{2} + 1) \log(u) + u_{tt} - 2 u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 4. Missing: (0, 0, u e<sup>-x</sup> cos(b x)), (0, 0, u e<sup>-x</sup> sin(b x)) | Parameters: b. |
| Lahno, Zhdanov, Magda I.9 | $-u (b^{2} + 1/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 4. Missing: (0, 0, u √x cos(b log(x))), (0, 0, u √x sin(b log(x))) | Parameters: b. |
| Lahno, Zhdanov, Magda I.14 | $-n u_{x}/x - u (b^{2} + (n - 1)^{2}/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 4. Missing: (0, 0, u x<sup>1/2 - n/2</sup> cos(b log(x))), (0, 0, u x<sup>1/2 - n/2</sup> sin(b log(x))) | Parameters: b, n. |
| Lahno, Zhdanov, Magda II.3 | $-k t u/x^{3} - u (1/4 - b^{2}) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 3. Missing: (0, 1, -k u/(x (9/4 - b<sup>2</sup>))) | Parameters: b, k. |
| Lahno, Zhdanov, Magda II.5 | $-k t u/x^{3} - u (b^{2} + 1/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 3. Missing: (0, 1, -k u/(x (b<sup>2</sup> + 9/4))), (0, 0, u √x cos(b log(x))), (0, 0, u √x sin(b log(x))) | Parameters: b, k. |
| Lahno, Zhdanov, Magda II.11 | $-k t u/x^{3} - n u_{x}/x - u (-b^{2} + (n - 1)^{2}) \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 3. Missing: (0, 1, -k u/(x (-b<sup>2</sup>/4 - n + (n - 1)<sup>2</sup>/4 + 2))), (0, 0, u x<sup>b/2 - n/2 + 1/2</sup>), (0, 0, u x<sup>-b/2 - n/2 + 1/2</sup>) | Parameters: b, k, n. |
| Lahno, Zhdanov, Magda II.12 | $-k t u/x^{3} - n u_{x}/x - u (n - 2) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 2. Rejected: (0, 1, 0). Missing: (0, 1, k u log(x)/(x (3 - n))), (0, 0, u/x), (0, 0, u x<sup>2 - n</sup>) | Parameters: k, n. |
| Lahno, Zhdanov, Magda II.13 | $-k t u/x^{3} - n u_{x}/x - u (b^{2} + (n - 1)^{2}/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 3. Missing: (0, 1, -k u/(x (b<sup>2</sup> - n + (n - 1)<sup>2</sup>/4 + 2))), (0, 0, u x<sup>1/2 - n/2</sup> cos(b log(x))), (0, 0, u x<sup>1/2 - n/2</sup> sin(b log(x))) | Parameters: b, k, n. |
| Lahno, Zhdanov, Magda III.7 | $-k t u - u (b^{2} + 1/4) \log(u) + u_{tt} - u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | dimension 4. Missing: (0, 0, u e<sup>-x/2</sup> cos(b x)), (0, 0, u e<sup>-x/2</sup> sin(b x)) | Parameters: b, k. |

</details>

### Too few conditions, infinite algebra (12)

MathLie leaves too few conditions (ξ, η partly unresolved), so the algebra comes out infinite.


| entry | equation | dimension | result |
|---|---|---:|---|
| Kamke 6.228 | $y'' (x y' - y) - (y'^{2} + 1)^{2} = 0$ | 2 | dimension infinite |
| CRC 2, 9.3.1, glacier case 1 | $-(H^{2} Φ(H ((A x + B)_{x} + H_{x})))_{x} + H_{t} - F(H) = 0$ | 2 | dimension infinite |
| CRC 3, 8.2.2, L1 | $y'' - f(y, y') = 0$ | 1 | dimension infinite |
| CRC 3, 8.3.3, L1 | $y''' - f(y, y', y'') = 0$ | 1 | dimension infinite |
| CRC 3, 8.3.3, L2;1 II | $y''' - f(x, y'') = 0$ | 2 | dimension infinite |
| CRC 3, 8.3.3, L3;8 II | $-3 y' y''^{2}/(y'^{2} + 1) + y''' - (y'^{2} + 1)^{2} f((x y'' - y'^{3} - y')/(y'^{2} + 1)^{3/2})/x^{2} = 0$ | 3 | dimension infinite |
| Popovych, Ivanova, Eshraghi 3.2 | $-be v/x^{2} + u (u^{2} + v^{2})^{2} + u (al/x^{2} + x^{2}) + u_{xx} - v_{t} = 0,\quad be u/x^{2} + u_{t} + v (u^{2} + v^{2})^{2} + v (al/x^{2} + x^{2}) + v_{xx} = 0$ | 4 | dimension infinite |
| Popovych, Ivanova, Eshraghi 3.3 | $-be v/x^{2} + u (u^{2} + v^{2})^{2} + u (al/x^{2} - x^{2}) + u_{xx} - v_{t} = 0,\quad be u/x^{2} + u_{t} + v (u^{2} + v^{2})^{2} + v (al/x^{2} - x^{2}) + v_{xx} = 0$ | 4 | dimension infinite |
| CRC 2, 13.3 | $-(u_{x} μ(lam))_{x} + u_{t} = 0,\quad lam_{t} - u_{x}^{a} g(lam) = 0$ | 4 | dimension infinite |
| CRC 1, 10.4 | $w_{xx} - (σ w_{t})^{1/σ} = 0$ | 6 | dimension infinite |
| AIMS 2026 I-(2) | $-(u^{m} u_{x}^{n})_{x} - e_{2} u^{m + n} + e_{3} u/(m + n - 1) + u_{t} = 0$ | 3 | dimension infinite |
| Kamke 6.133 | $y'^{2} - y' + y'' (x + y) = 0$ | 3 | dimension infinite |

### Solutions of the determining equations lost (1)

MathLie's determining equations are right (delierium's Janet basis of them, from DeterminingEquations, has rank 8: the equation is linearizable), but its solver returns ξ = k1, η = 0 only: it loses the solutions of the system with trigonometric coefficients.


| entry | equation | dimension | result |
|---|---|---:|---|
| Bluman-Anco Exercise 3.5-3 | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 1 |

### Indeterminate in the generators (1)

MathLie's generators contain Indeterminate or ComplexInfinity (from its solution in hypergeometric functions), so they are no generators.


| entry | equation | dimension | result |
|---|---|---:|---|
| Kamke 3.34 | $a x y - b + 2 x y''' + 3 y'' = 0$ | 4 | dimension 1. Rejected: (0, Indeterminate) |
