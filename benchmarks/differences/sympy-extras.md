# sympy-extras: the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#sympy-extras), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Published generators rejected (73)

### Regression after 0.0.3 (72)

sympy-extras 0.0.3 accepts these generators, fbca643a rejects them; most equations have an arbitrary function of a compound argument, e.g. y'' = f(x + y) with (1, -1) (Upabjojr/sympy-extras#76).

<details><summary>The 72 entries</summary>


| entry | equation | dimension | published | rejected | rejected generators |
|---|---|---|---:|---:|---|
| Olver 2.62 | $u'' x^{2} - H(-u + u' x) = 0$ | 2 | 2 | 2 | (0, x), (x, 0) |
| PDEBench SWE: shallow water, flat bottom | $(h u)_{x} + (h v)_{y} + h_{t} = 0,\quad (g h^{2}/2 + h u^{2})_{x} + (h u v)_{y} + (h u)_{t} = 0,\quad (g h^{2}/2 + h v^{2})_{y} + (h u v)_{x} + (h v)_{t} = 0$ | 9 | 9 | 6 | (t, 0, 0, 0, 1, 0), (0, t, 0, 0, 0, 1), (-y, x, 0, 0, -v, u), (x, y, t, 0, 0, 0), (x, y, 0, 2 h, u, v), (t x, t y, t<sup>2</sup>, -2 h t, -t u + x, -t v + y) |
| Baumann 5.6.11: Taylor's spherical blast wave | $ρ (u_{r} + 2 u/r) + ρ_{r} u + ρ_{t} = 0,\quad p0 p_{r}/ρ + u u_{r} + u_{t} = 0,\quad (p/ρ^{g})_{r} u + (p/ρ^{g})_{t} = 0$ | 4 | 4 | 3 | (0, t, 2 ρ, -u, 0), (r, 0, -2 ρ, u, 0), (0, 0, -ρ, 0, -p) |
| Didovych: (1+2)-dimensional simplified Keller-Segel system | $(c_{x} ρ)_{x} + (c_{y} ρ)_{y} + ρ_{t} - ρ_{xx} - ρ_{yy} = 0,\quad c_{xx} + c_{yy} + ρ = 0$ | infinite | 9 | 1 | (x, y, 2 t, -2 ρ, 0) |
| Cherniha-Davydovych-King Table 1, case 3 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{a} e^{v}) + u_{t} = 0,\quad u^{c - k} G(u^{a} e^{v}) + v_{xx} = 0$ | 3 | 3 | 1 | (x (c - k), 2 c t, -2 u, 2 a) |
| Cherniha-Davydovych-King Table 1, case 4 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{b} v) + u_{t} = 0,\quad u^{c - k} v G(u^{b} v) + v_{xx} = 0$ | 3 | 3 | 1 | (x (c - k), 2 c t, -2 u, 2 b v) |
| Cherniha-Davydovych-King Table 1, case 8 | $-(u_{x}/u^{4/3})_{x} - u F(u v^{3}) + u_{t} = 0,\quad u G(u v^{3}) + v_{xx} = 0$ | 4 | 4 | 2 | (2 x, 0, -3 u, v), (x<sup>2</sup>, 0, -3 u x, v x) |
| Cherniha-Davydovych-King Table 1, case 10 | $-(u_{x} e^{u})_{x} + u_{t} - F(a u + v) e^{u (c + 1)} = 0,\quad v_{xx} + G(a u + v) e^{c u} = 0$ | 3 | 3 | 1 | (c x, t (2 c + 2), -2, 2 a) |
| Cherniha-Davydovych-King Table 1, case 11 | $-(u_{x} e^{u})_{x} + u_{t} - F(v e^{b u}) e^{u (c + 1)} = 0,\quad v G(v e^{b u}) e^{c u} + v_{xx} = 0$ | 3 | 3 | 1 | (c x, t (2 c + 2), -2, 2 b v) |
| CRC 2, 11.2.1: 2D shallow water equations | $H_{x} g + u u_{x} + u_{t} + u_{y} v = 0,\quad H_{y} g + u v_{x} + v v_{y} + v_{t} = 0,\quad H (u_{x} + v_{y}) + H_{t} + H_{x} u + H_{y} v = 0$ | 9 | 9 | 4 | (y, -x, 0, v, -u, 0), (x, y, t, 0, 0, 0), (x, y, 0, u, v, 2 H), (t x, t y, t<sup>2</sup>, -t u + x, -t v + y, -2 H t) |
| CRC 2, 12.1.2.2 | $t^{-a - 2} f(t^{a} x) + u u_{x} + u_{t} + u_{y} v - u_{yy} = 0,\quad u_{x} + v_{y} = 0$ | infinite | 4 | 1 | (-2 a x, y, 2 t, u (-2 a - 2), -v) |
| CRC 2, 12.1.2.2 | $u u_{x} + u_{t} + u_{y} v - u_{yy} + f(x e^{-t}) e^{t} = 0,\quad u_{x} + v_{y} = 0$ | infinite | 4 | 1 | (x, 0, 1, u, 0) |
| CRC 2, 14.1.3.1: nonlinear elasticity, homogeneous | $-(v_{x}/(v_{x}^{2} + w_{x}^{2})^{m})_{x} + v_{tt} = 0,\quad -(w_{x}/(v_{x}^{2} + w_{x}^{2})^{m})_{x} + w_{tt} = 0$ | 9 | 9 | 3 | (x, t, v, w), (0, m t, v, w), (0, 0, -w, v) |
| CRC 2, 14.2.1.1: plane plasticity, stresses | $-2 K (th_{x} \sin(2 th) - th_{y} \cos(2 th)) + s_{x} = 0,\quad 2 K (th_{x} \cos(2 th) + th_{y} \sin(2 th)) + s_{y} = 0$ | infinite | 5 | 2 | (x, y, 0, 0), (y, -x, 0, -1) |
| CRC 2, 14.2.1.1: plane plasticity with velocities | $-2 K (th_{x} \sin(2 th) - th_{y} \cos(2 th)) + s_{x} = 0,\quad 2 K (th_{x} \cos(2 th) + th_{y} \sin(2 th)) + s_{y} = 0,\quad (u_{x} - v_{y}) \sin(2 th) - (u_{y} + v_{x}) \cos(2 th) = 0,\quad u_{x} + v_{y} = 0$ | infinite | 9 | 2 | (x, y, 0, 0, 0, 0), (y, -x, 0, -1, v, -u) |
| CRC 2, 15.1 | $2 hf/r + hf_{r} + p_{r} + ρ (v v_{r} + v_{t}) = 0,\quad ρ (v_{r} + v/r) + ρ_{r} v + ρ_{t} = 0,\quad gam p (v_{r} + v/r) + p_{r} v + p_{t} = 0,\quad hf (2 v_{r} + v/r) + hf_{r} v + hf_{t} = 0$ | 4 | 4 | 3 | (r, t, 0, 0, 0, 0), (0, t, -v, 2 ρ, 0, 0), (0, 0, 0, ρ, p, hf) |
| CRC 2, 15.1 | $hz_{r} + p_{r} + ρ (v v_{r} + v_{t}) = 0,\quad ρ (v_{r} + v/r) + ρ_{r} v + ρ_{t} = 0,\quad gam p (v_{r} + v/r) + p_{r} v + p_{t} = 0,\quad 2 hz (v_{r} + v/r) + hz_{r} v + hz_{t} = 0$ | 4 | 4 | 3 | (r, t, 0, 0, 0, 0), (0, t, -v, 2 ρ, 0, 0), (0, 0, 0, ρ, p, hz) |
| CRC 2, 15.1 | $hz_{r} + p_{r} + ρ (v v_{r} + v_{t}) = 0,\quad ρ (v_{r} + v/r) + ρ_{r} v + ρ_{t} = 0,\quad 2 p (v_{r} + v/r) + p_{r} v + p_{t} = 0,\quad 2 hz (v_{r} + v/r) + hz_{r} v + hz_{t} = 0$ | infinite | 7 | 6 | (r, t, 0, 0, 0, 0), (0, t, -v, 2 ρ, 0, 0), (0, 0, 0, ρ, p, hz), (r t, t<sup>2</sup>, r - t v, -2 ρ t, -4 p t, -4 hz t), (0, 0, 0, 0, -hz, hz), (0, 0, 0, 0, -hz<sup>2</sup>/p, hz<sup>2</sup>/p) |
| CRC 2, 15.2: 2D ideal MHD | $ρ (v1_{x} + v2_{y}) + ρ_{t} + ρ_{x} v1 + ρ_{y} v2 = 0,\quad R h h_{x} + p_{x} + ρ (v1 v1_{x} + v1_{t} + v1_{y} v2) = 0,\quad R h h_{y} + p_{y} + ρ (v1 v2_{x} + v2 v2_{y} + v2_{t}) = 0,\quad h (v1_{x} + v2_{y}) + h_{t} + h_{x} v1 + h_{y} v2 = 0,\quad gam p (v1_{x} + v2_{y}) + p_{t} + p_{x} v1 + p_{y} v2 = 0$ | 9 | 9 | 4 | (y, -x, 0, v2, -v1, 0, 0, 0), (x, y, 0, v1, v2, -2 ρ, 0, 0), (0, 0, t, -v1, -v2, 2 ρ, 0, 0), (0, 0, 0, 0, 0, 2 ρ, h, 2 p) |
| CRC 2, 15.2 | $ρ (v1_{x} + v2_{y}) + ρ_{t} + ρ_{x} v1 + ρ_{y} v2 = 0,\quad R h h_{x} + p_{x} + ρ (v1 v1_{x} + v1_{t} + v1_{y} v2) = 0,\quad R h h_{y} + p_{y} + ρ (v1 v2_{x} + v2 v2_{y} + v2_{t}) = 0,\quad h (v1_{x} + v2_{y}) + h_{t} + h_{x} v1 + h_{y} v2 = 0,\quad 2 p (v1_{x} + v2_{y}) + p_{t} + p_{x} v1 + p_{y} v2 = 0$ | infinite | 12 | 7 | (y, -x, 0, v2, -v1, 0, 0, 0), (x, y, 0, v1, v2, -2 ρ, 0, 0), (0, 0, t, -v1, -v2, 2 ρ, 0, 0), (0, 0, 0, 0, 0, 2 ρ, h, 2 p), (t x, t y, t<sup>2</sup>, -t v1 + x, -t v2 + y, -2 ρ t, -2 h t, -4 p t), (0, 0, 0, 0, 0, 0, ρ, -R h ρ), (0, 0, 0, 0, 0, 0, h, -R h<sup>2</sup>) |
| CRC 2, 15.3.2: 1D viscous MHD | $(ρ v)_{x} + ρ_{t} = 0,\quad h h_{x}/(4 π ρ) + p_{x}/ρ + v v_{x} + v_{t} = 0,\quad (h v)_{x} - (h_{x} k/(p/ρ)^{m})_{x} + h_{t} = 0,\quad gam p v_{x} - h_{x}^{2} k (gam - 1)/(4 π (p/ρ)^{m}) + p_{t} + p_{x} v = 0$ | 5 | 5 | 2 | (0, 0, 0, ρ, p, h/2), (x, t (2 m + 2)/(2 m + 1), -v/(2 m + 1), 0, -2 p/(2 m + 1), -h/(2 m + 1)) |
| CRC 2, 17.9: nonlinear geometric optics | $-a ρ_{x} + v v_{x} + v_{t} = 0,\quad (ρ v)_{x} + ρ_{t} = 0$ | infinite | 7 | 4 | (x, t, 0, 0), (0, -t, v, 2 ρ), (-3 a ρ t - 3 t v<sup>2</sup>/2, -3 t v + x, -2 a ρ + v<sup>2</sup>/2, 2 ρ v), (a ρ + v<sup>2</sup>/2, v, 0, 0) |
| EqWorld 1.4.2 | $a k (a^{2} + b^{2})^{n} + a_{xx} - b_{t} = 0,\quad a_{t} + b k (a^{2} + b^{2})^{n} + b_{xx} = 0$ | 5 | 5 | 1 | (x, 2 t, -a/n, -b/n) |
| Bluman-Kumei Exercise 3.3-4 | $2 (lam y' (kap + y)^{ν})' + x y' = 0$ | 1 | 1 | 1 | (ν x, 2 kap + 2 y) |
| CRC 1, 10.11 | $-(lam u_{x} (μ + u)^{ν})_{x} + u_{t} + u_{tt} = 0$ | 3 | 3 | 1 | (ν x, 0, 2 μ + 2 u) |
| EqWorld ODE 3.4 | $y'' - f(a y + b x + c) = 0$ | 1 | 1 | 1 | (-a/b, 1) |
| EqWorld ODE 3.5 | $y'' - f(a x^{2} + b x + c + y) = 0$ | 1 | 1 | 1 | (-1, 2 a x + b) |
| EqWorld ODE 3.6 | $y'' - f(y/x)/x = 0$ | 1 | 1 | 1 | (x, y) |
| EqWorld ODE 3.7 | $y'' - f(y/x)/x^{3} = 0$ | 1 | 1 | 1 | (x<sup>2</sup>, x y) |
| EqWorld ODE 3.8 | $y'' - f(y/\sqrt{x})/x^{3/2} = 0$ | 1 | 1 | 1 | (2 x, y) |
| EqWorld ODE 3.9 | $-x^{k - 2} f(y/x^{k}) + y'' = 0$ | 1 | 1 | 1 | (x/k, y) |
| EqWorld ODE 3.10 | $y'' - y f(x^{n} y^{m})/x^{2} = 0$ | 1 | 1 | 1 | (-m x/n, y) |
| EqWorld ODE 3.11 | $y'' - f(y/\sqrt{a x^{2} + b x + c})/(a x^{2} + b x + c)^{3/2} = 0$ | 1 | 1 | 1 | (a x<sup>2</sup> + b x + c, y (2 a x + b)/2) |
| EqWorld ODE 3.12 | $y'' - f(y e^{a x}) e^{-a x} = 0$ | 1 | 1 | 1 | (-1/a, y) |
| EqWorld ODE 3.13 | $-y f(y^{m} e^{a x}) + y'' = 0$ | 1 | 1 | 1 | (-m/a, y) |
| EqWorld ODE 3.14 | $y'' - f(x^{n} e^{a y})/x^{2} = 0$ | 1 | 1 | 1 | (-a x/n, 1) |
| EqWorld ODE 3.15 | $-ψ''(x) y/ψ(x) + y'' - f(y/ψ(x))/ψ(x)^{3} = 0$ | 1 | 1 | 1 | (ψ(x)<sup>2</sup>, y D(ψ(x), x) ψ(x)) |
| EqWorld ODE 3.29 | $x y'' - x^{n - 1} f(x^{n} y) + y' (n + 1) = 0$ | 1 | 1 | 1 | (-x/(n x<sup>n</sup>), y/x<sup>n</sup>) |
| EqWorld ODE 3.31 | $a y' + y'' - f(y e^{a x}) e^{a x} = 0$ | 1 | 1 | 1 | (-e<sup>-a x</sup>/a, y e<sup>-a x</sup>) |
| EqWorld ODE 3.32 | $x y'' - y' f(x^{n} e^{a y}) = 0$ | 1 | 1 | 1 | (-a x/n, 1) |
| EqWorld ODE 3.33 | $x^{2} y'' + x y' - f(x^{n} e^{a y}) = 0$ | 1 | 1 | 1 | (-a x/n, 1) |
| EqWorld ODE 3.48 | $y'' - f(x) g(x y' - y) = 0$ | 1 | 1 | 1 | (0, x) |
| EqWorld ODE 3.49 | $y'' - y f(x y'/y)/x^{2} = 0$ | 2 | 2 | 2 | (0, y), (x, 0) |
| EqWorld ODE 3.50 | $g'(x) y'/2 + y'' g(x) - f(y) h(y' √(g(x))) = 0$ | 1 | 1 | 1 | (√(g(x)), 0) |
| CRC 2, 8.16.1 (8.385) | $b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) - f(u_{t}^{2} - u_{x}^{2} - u_{y}^{2})/u = 0$ | 7 | 7 | 3 | (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0) |
| CRC 2, 8.16.1 (8.386) | $b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) - f(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) = 0$ | 7 | 7 | 3 | (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0) |
| CRC 2, 8.16.1 (8.390) | $u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy} + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) = 0$ | 8 | 8 | 3 | (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0) |
| CRC 2, 9.3.1, glacier case 2 | $-(H^{2} Φ(H ((A \sqrt{x})_{x} + H_{x})))_{x} - C + H_{t} = 0$ | 2 | 2 | 1 | (2 x, t, H) |
| CRC 2, 9.3.1, glacier case 2, A = 0 | $-(H^{2} Φ(H ((0)_{x} + H_{x})))_{x} - C + H_{t} = 0$ | 3 | 3 | 1 | (2 x, t, H) |
| CRC 3, 8.3.3, L2;2 I | $-y''^{2} f(y', x y'') + y''' = 0$ | 2 | 2 | 1 | (x, y) |
| CRC 3, 8.3.3, L2;2 II | $-y' f(x, y''/y') + y''' = 0$ | 2 | 2 | 1 | (0, y) |
| CRC 3, 8.3.3, L3;3 I | $-y''^{2} f(y'' e^{y'}) + y''' = 0$ | 3 | 3 | 1 | (x, x + y) |
| CRC 3, 8.3.3, L3;3 II | $-y'' f(e^{x}/y'') + y''' = 0$ | 3 | 3 | 1 | (1, y) |
| CRC 3, 8.3.3, L3;4 I | $-y''^{3/2} f(y''/y'^{2}) + y''' = 0$ | 3 | 3 | 1 | (x, 0) |
| CRC 3, 8.3.3, L3;4 II | $-y''^{2} f(x y'') + y''' = 0$ | 3 | 3 | 1 | (x, y) |
| CRC 3, 8.3.3, L3;6 I | $-y''^{(a - 3)/(a - 2)} f(y'^{a - 2} y''^{1 - a}) + y''' = 0$ | 3 | 3 | 1 | (x, a y) |
| CRC 3, 8.3.3, L3;6 II | $-y''^{(2 - 3 a)/(1 - 2 a)} f(x^{1 - 2 a} y''^{1 - a}) + y''' = 0$ | 3 | 3 | 1 | (x (1 - a), y) |
| CRC 3, 8.3.3, L3;7 I | $-y''^{2} (3 y' + f(y'' e^{-b \arctan(y')}/(y'^{2} + 1)^{3/2}))/(y'^{2} + 1) + y''' = 0$ | 3 | 3 | 1 | (b x + y, b y - x) |
| CRC 3, 8.3.3, L3;7 II | $-y'' (-3 x + f(y'' (x^{2} + 1)^{3/2} e^{-b \arctan(x)}))/(x^{2} + 1) + y''' = 0$ | 3 | 3 | 1 | (x<sup>2</sup> + 1, y (b + x)) |
| CRC 3, 8.3.3, L3;8 I | $y''' - 3 y''^{2}/y' - y'^{4} f((2 x y'' + y')/y'^{3})/x^{2} = 0$ | 3 | 3 | 2 | (x, y), (2 x y, y<sup>2</sup>) |
| CRC 3, 8.3.3, L3;8 II | $-3 y' y''^{2}/(y'^{2} + 1) + y''' - (y'^{2} + 1)^{2} f((x y'' - y'^{3} - y')/(y'^{2} + 1)^{3/2})/x^{2} = 0$ | 3 | 3 | 2 | (x, y), (2 x y, -x<sup>2</sup> + y<sup>2</sup>) |
| CRC 3, 8.3.3, L3;8 III | $-3 y' y''^{2}/(y'^{2} - 1) + y''' - (y'^{2} - 1)^{2} f((x y'' + y'^{3} - y')/(1 - y'^{2})^{3/2})/x^{2} = 0$ | 3 | 3 | 2 | (x, y), (2 x y, x<sup>2</sup> + y<sup>2</sup>) |
| Orhan (10) | $(c n y^{n - 1} y'/m^{2})' - c y^{n} = 0$ | 8 | 8 | 2 | (sinh(2 m x), m y<sup>n</sup> y<sup>1 - n</sup> cosh(2 m x)/n), (cosh(2 m x), m y<sup>n</sup> y<sup>1 - n</sup> sinh(2 m x)/n) |
| Marquez, Bruzon, case 2 | $-(((f1 + u)^{p})_{x} c_{1})_{x} - (u_{tx} (b1 x + b2))_{x} + u_{tt} = 0$ | 2 | 2 | 1 | (b1 x + b2, b1 t, 0) |
| Marquez, Bruzon, case 5 | $-(((f1 + u)^{p})_{x} c_{1})_{x} - (b1 u_{tx})_{x} + u_{tt} = 0$ | 3 | 3 | 1 | (x, 2 t, (2 f1 + 2 u)/(1 - p)) |
| Bruzon, Garrido, Recio (6) | $(f1 (a + u)^{m} + f2 u)_{x} + (g1 (a + u)^{n})_{xxx} + (h1 (a + u)^{q})_{xyy} + u_{t} = 0$ | 4 | 4 | 1 | (t (3 m - n - 2), 2 f2 t (m - 1) + x (m - n), y (m - q), -2 a - 2 u) |
| Marquez, Recio, Gandarias (2) | $-(a (c + u)^{p} - u_{xx})_{xx} + ν u_{t} = 0$ | 3 | 3 | 1 | (x, 4 t, (-2 c - 2 u)/(p - 1)) |
| GeM (4.3) | $(R V)_{x} + R_{t} = 0,\quad P_{x} + R (V V_{x} + V_{t}) = 0,\quad 3 P V_{x} + P_{t} + P_{x} V = 0$ | 7 | 7 | 4 | (x, t, 0, 0, 0), (x, 0, V, P, -R), (0, 0, 0, P, R), (t x, t<sup>2</sup>, -V t + x, -3 P t, -R t) |
| SymPy test_lie_group abaco2_similar: -F(a*x + b*y(x)) + D(y(x), x) | $y' - F(a x + b y) = 0$ | infinite | 1 | 1 | (1, -a/b) |
| SymPy test_lie_group abaco2_unique_unknown: -x<sup>a - 1</sup>*F(y(x)<sup>b</sup>/b + x<sup>a</sup>/a)*y(x)<sup>1 - b</sup> + D(y(x), x) | $-x^{a - 1} y^{1 - b} F(y^{b}/b + x^{a}/a) + y' = 0$ | infinite | 1 | 1 | (x/x<sup>a</sup>, -y/y<sup>b</sup>) |
| SymPy test_lie_group abaco2_unique_unknown eq2: tan(F(x<sup>2</sup> + y(x)<sup>2</sup>) + atan(x/y(x))) + D(y(x), x) | $y' + \tan(F(x^{2} + y^{2}) + \arctan(x/y)) = 0$ | infinite | 1 | 1 | (-y, x) |
| Polyanin-Zaitsev 2.6.1.2 | $-A x^{n + 1} y^{m} + x y'' - y' (-m - n - 3)/(m + 1) = 0$ | 2 | 2 | 1 | (x<sup>(m - n - 1)/(m + 1)</sup>, x<sup>(-n - 2)/(m + 1)</sup> y (-n - 2)/(m + 1)) |

</details>

### Simplification without assumptions (1)

The residue has ((1 - x)/(1 + x))<sup>A</sup> next to (1 + x)<sup>A + 2</sup> (1 - x)<sup>2 - A</sup>; it vanishes once the power is split, which holds on -1 < x < 1, where c(x) is real (checked with x = (1 - q)/(1 + q), q > 0). sympy-extras' `check_symmetry` simplifies without assumptions on x; delierium checks locally, for positive bases.


| entry | equation | dimension | published | rejected | rejected generators |
|---|---|---|---:|---:|---|
| Bluman-Anco (4.64) | $u_{tt} - u_{xx} (1 - x)^{2 - A} (x + 1)^{A + 2} = 0$ | infinite | 4 | 1 | (t (1 - x<sup>2</sup>), -A t<sup>2</sup>/2 - ((1 - x)/(x + 1))<sup>A</sup>/(2 A), t u (A/2 - x)) |

## Fewer generators than the dimension (553)

### Polynomial ansatz of degree ≤ 2 (553)

sympy-extras' ansatz has polynomials of degree ≤ 2 only, so it misses the generators of higher degree or with other functions; the ones it finds are correct. Where the published list has the missing generators, they are named.

<details><summary>The 553 entries</summary>


| entry | equation | dimension | sympy-extras | published generators outside the ansatz |
|---|---|---:|---:|---|
| Arrigo 2.19 (modified Emden equation) | $y^{3} + 3 y y' + y'' = 0$ | 8 | 3 | (y, -y<sup>3</sup>), (x y, -x y<sup>3</sup> + y<sup>2</sup>) |
| Schwarz Example 5.46 | $-x y y'^{2} y'' + 2 x y'^{4} - 2 y^{2} y' y'' + 3 y y'^{3} + y y' y''' - 3 y y''^{2} + 3 y'^{2} y'' - y^{3} y''/x - y^{2} y'^{2}/x + y^{2} y'''/x - 12 y y' y''/x + 15 y'^{3}/x - 3 y^{3} y'/x^{2} - 3 y^{2} y''/x^{2} - 3 y y'^{2}/x^{2} - y^{4}/x^{3} - 9 y^{2} y'/x^{3} - 3 y^{3}/x^{4} = 0$ | 5 | 1 | – |
| Schwarz Example 5.13 | $4 x^{6} y'^{4} - 4 x^{4} y'^{2} y'' (x^{2} y - 2) + 24 x^{3} y'^{3} + 24 x^{2} y y'^{2} + x^{2} y''^{2} (x^{2} y - 2)^{2} + 24 x y^{2} y' - 8 x y' y'' (x^{2} y - 2) + 8 y^{3} + 16 y'^{2} = 0$ | 3 | 1 | – |
| Schwarz Example 5.16, (5.33) | $-2 x^{2} e^{(-2 y y' - 1)/(2 x)} + y y'' + y'^{2} - y y'/x - 1/(2 x) = 0$ | 3 | 0 | – |
| Schwarz Example 5.33 | $x^{5} y^{6} y' y''' - 3 x^{5} y^{6} y''^{2} + 6 x^{5} y^{5} y'^{2} y'' - 6 x^{5} y^{4} y'^{4} + 3 x^{4} y^{6} y' y'' - 6 x^{4} y^{5} y'^{3} + 2 x^{3} y^{4} y'^{2} y'' - 4 x^{3} y^{3} y'^{4} - y'^{5} = 0$ | 3 | 2 | – |
| Schwarz Example 5.43 | $-8 x y^{2} y'/(2 x - 1) + y^{2} y''' - 6 y y' y'' + 6 y'^{3} + 3 y^{2} y''/x - 6 y y'^{2}/x = 0$ | 4 | 2 | – |
| Schwarz Example 5.45 | $-4 x y'^{5} + 4 y + y'^{4} (-16 x + 4 y) + y'^{3} (-24 x + 16 y) + y'^{2} (-16 x + 24 y) + y' (-4 x + 16 y) - y''^{2} (3 x + 3 y - 3/2) + y''' (y' + 1) (x + y - 1/2) = 0$ | 4 | 2 | – |
| Schwarz Example 5.49 | $y y' y''' - 3 y y''^{2} + 3 y'^{2} y'' + y^{2} y'''/x - 12 y y' y''/x + 15 y'^{3}/x - 3 y^{2} y''/x^{2} - 3 y y'^{2}/x^{2} - 9 y^{2} y'/x^{3} - 3 y^{3}/x^{4} = 0$ | 7 | 2 | – |
| Schwarz Example 5.1 | $2 y y'' - y'^{2} = 0$ | 8 | 4 | – |
| Schwarz Example 5.10 | $-2 x y'^{2} (x - 1)/(x + 1) - y y' (4 x - 4)/(x + 1) + y'' - y^{2} (2 x - 2)/(x (x + 1)) + y (2 x + 1)/(x (x + 1)^{2}) + y' (4 x^{2} + 5 x + 2)/(x (x + 1)^{2}) = 0$ | 1 | 0 | – |
| Schwarz Example 5.37 a | $x^{10} y'' y''' + 2 x^{9} y' y''' + x^{8} y''^{2} (6 x - 1) + 2 x^{7} y' y'' (9 x - 2) + 4 x^{6} y'^{2} (3 x - 1) - 1 = 0$ | 3 | 2 | – |
| Schwarz Example 5.37 b | $x^{10} y'' y''' + 2 x^{8} y' y''' (x + 1) + x^{8} y''^{2} (6 x + 1) + x^{6} y y''' + x^{6} y' y'' (18 x^{2} + 16 x + 1) + 6 x^{5} y y'' + 2 x^{4} y'^{2} (x + 1) (6 x^{2} + 2 x - 1) + 3 x^{2} y y' (2 x^{2} - 1) - y^{2} - 1 = 0$ | 3 | 1 | – |
| Schwarz Example 5.37 c | $x^{10} y'' y''' + 6 x^{9} y''^{2} + x^{8} y' y''' (2 x + 1) + x^{6} y' y'' (18 x^{2} + 6 x - 1) + x^{4} y'^{2} (2 x + 1) (6 x^{2} - 1) - 1 = 0$ | 3 | 2 | – |
| Schwarz Example 5.37 d | $x^{10} y'' y''' + 2 x^{8} y' y''' (x + 2) + 3 x^{8} y''^{2} (2 x + 1) + 3 x^{6} y y''' + x^{6} y' y'' (18 x^{2} + 36 x + 11) + 6 x^{4} y y'' (3 x + 1) + 2 x^{4} y'^{2} (x + 2) (6 x^{2} + 6 x - 1) + 3 x^{2} y y' (6 x^{2} + 4 x - 5) - 9 y^{2} - 1 = 0$ | 3 | 1 | – |
| Schwarz Example 5.39 | $4 x y'^{6} + y^{3} y' y''' (y' + y/x) - y^{3} y''^{2} (3 y' + y/(2 x)) - y^{2} y'^{2} y'' (y' + 11 y/x) + 16 y y'^{5} + 22 y^{2} y'^{4}/x = 0$ | 4 | 3 | – |
| Schwarz Example 5.40 | $-x^{8} y''^{3} - 6 x^{6} y''^{2} (2 x y' + y) - 64 x^{5} y'^{3} - 96 x^{4} y y'^{2} - 8 x^{2} y^{3} - y' (48 x^{3} y^{2} - 18/x^{2}) - y'' (48 x^{6} y'^{2} + 48 x^{5} y y' + 12 x^{4} y^{2} - 9/x) + y''' + 6 y/x^{3} = 0$ | 4 | 2 | – |
| Schwarz Example 5.44 | $-x y'^{5} (8 y^{3} - 6 y + 3) + y^{3} (y - 1/2) (y' y''' - 3 y''^{2}) - y^{2} y'^{2} y'' (3 y - 3/2) + y y'^{4} (4 y^{3} - 6 y + 3) = 0$ | 4 | 2 | – |
| Schwarz Example 5.47 | $3 x y^{2} y'^{5} + 8 x y y'^{5} + 6 x y'^{5} - 3 y^{3} y'^{4} - 4 y^{3} y'^{2} y'' + y^{3} y' y''' - 3 y^{3} y''^{2} - 8 y^{2} y'^{4} - 3 y^{2} y'^{2} y'' - 6 y y'^{4} = 0$ | 5 | 2 | – |
| Schwarz Example 5.51 | $y (9/16 + 9/x^{2}) - y'' (5/2 + 20/x^{2}) + y'''' + 40 y'/x^{3} = 0$ | 8 | 1 | – |
| Hydon Example 4.1 | $-4 y - y' (-2 x + 3/x) + y'' = 0$ | 8 | 2 | – |
| y''' = 1 | $y''' - 1 = 0$ | 7 | 5 | – |
| y'''' = 0 | $y'''' = 0$ | 8 | 7 | (0, x<sup>3</sup>) |
| harmonic oscillator | $y + y'' = 0$ | 8 | 2 | (0, sin(x)), (0, cos(x)) |
| Schwarz Example 6.15: Kamke 6.124 after x -> y/x, y -> 1/x | $y'' - y'^{3}/x - 3 y'^{2}/x - 3 y'/x + 3 y y'^{2}/x^{2} + 6 y y'/x^{2} + 3 y/x^{2} - 3 y^{2} y'/x^{3} - 3 y^{2}/x^{3} + y^{3}/x^{4} = 0$ | 8 | 2 | – |
| Schwarz canonical form 6.26 (b) | $(v - 2 v' + v'')^{2} + (v - 2 v' + v'') (v' - 2 v'' + v''') + 1 = 0$ | 3 | 1 | (0, e<sup>u</sup>), (0, u e<sup>u</sup>) |
| Schwarz canonical form 6.26 (c) | $(-v' + v'')^{2} + (-v' + v'') (-v'' + v''') + 1 = 0$ | 3 | 2 | (0, e<sup>u</sup>) |
| Schwarz canonical form 6.26 (d) | $(3 v - 4 v' + v'')^{2} + (3 v - 4 v' + v'') (3 v' - 4 v'' + v''') + 1 = 0$ | 3 | 1 | (0, e<sup>u</sup>), (0, e<sup>3 u</sup>) |
| Schwarz canonical form (6.80) | $-8 u v'/(2 u - 1) + 8 v/(2 u - 1) + v''' = 0$ | 4 | 2 | (0, e<sup>2 u</sup>) |
| Schwarz canonical form (6.81) | $v''' + 8 v'/(u^{4} (u - 2)) - 8 v/(u^{5} (u - 2)) = 0$ | 4 | 2 | – |
| Schwarz canonical form 6.35 | $-v'' + v''' = 0$ | 5 | 4 | (0, e<sup>u</sup>) |
| Schwarz canonical form 6.36 | $3 v' - 4 v'' + v''' = 0$ | 5 | 3 | (0, e<sup>u</sup>), (0, e<sup>3 u</sup>) |
| Olver 2.62 | $u'' x^{2} - H(-u + u' x) = 0$ | 2 | 0 | – |
| Kamke 1.535 | $8 x y'^{3} - 12 y y'^{2} + 9 y = 0$ | 3 | 1 | ((3 x + √(9 x<sup>2</sup> - 4 y<sup>2</sup>))<sup>2/3</sup>, 3 y/(3 x + √(9 x<sup>2</sup> - 4 y<sup>2</sup>))<sup>1/3</sup>), ((3 x - √(9 x<sup>2</sup> - 4 y<sup>2</sup>))<sup>2/3</sup>, 3 y/(3 x - √(9 x<sup>2</sup> - 4 y<sup>2</sup>))<sup>1/3</sup>) |
| isotropic harmonic oscillator in the plane | $x + x'' = 0,\quad y + y'' = 0$ | 15 | 5 | (0, sin(t), 0) |
| heat equation with logarithmic source | $-u \log(u) + u_{t} - u_{xx} = 0$ | 4 | 2 | (e<sup>t</sup>, 0, -u x e<sup>t</sup>/2), (0, 0, u e<sup>t</sup>) |
| Baumann 5.6.11: Taylor's spherical blast wave | $ρ (u_{r} + 2 u/r) + ρ_{r} u + ρ_{t} = 0,\quad p0 p_{r}/ρ + u u_{r} + u_{t} = 0,\quad (p/ρ^{g})_{r} u + (p/ρ^{g})_{t} = 0$ | 4 | 1 | – |
| Torrisi, Tracina (98): advection reaction diffusion system | $-f_{0} u u_{xx} - f_{0} u_{x}^{2} + g0 u - g1 u^{2} - g2 v - g3 - u u_{x} + u_{t} = 0,\quad v_{t} - (-2 g0 + u) (g2 v + g3)/g2 = 0$ | 3 | 2 | (0, e<sup>g0 t</sup>, -g0 u e<sup>g0 t</sup>, -2 g0 (g2 v + g3) e<sup>g0 t</sup>/g2) |
| Cherniha-Davydovych-King Table 1, case 3 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{a} e^{v}) + u_{t} = 0,\quad u^{c - k} G(u^{a} e^{v}) + v_{xx} = 0$ | 3 | 2 | – |
| Cherniha-Davydovych-King Table 1, case 4 | $-(u^{k} u_{x})_{x} - u^{c + 1} F(u^{b} v) + u_{t} = 0,\quad u^{c - k} v G(u^{b} v) + v_{xx} = 0$ | 3 | 2 | – |
| Cherniha-Davydovych-King Table 1, case 8 | $-(u_{x}/u^{4/3})_{x} - u F(u v^{3}) + u_{t} = 0,\quad u G(u v^{3}) + v_{xx} = 0$ | 4 | 2 | – |
| Cherniha-Davydovych-King Table 1, case 10 | $-(u_{x} e^{u})_{x} + u_{t} - F(a u + v) e^{u (c + 1)} = 0,\quad v_{xx} + G(a u + v) e^{c u} = 0$ | 3 | 2 | – |
| Cherniha-Davydovych-King Table 1, case 11 | $-(u_{x} e^{u})_{x} + u_{t} - F(v e^{b u}) e^{u (c + 1)} = 0,\quad v G(v e^{b u}) e^{c u} + v_{xx} = 0$ | 3 | 2 | – |
| CRC 2, 11.2.1: 2D shallow water equations | $H_{x} g + u u_{x} + u_{t} + u_{y} v = 0,\quad H_{y} g + u v_{x} + v v_{y} + v_{t} = 0,\quad H (u_{x} + v_{y}) + H_{t} + H_{x} u + H_{y} v = 0$ | 9 | 5 | – |
| CRC 2, 18.1 case 1.4 | $-J ph_{t} th_{t} \sin(2 th) - J ph_{tt} \sin(th)^{2} - b ph_{t} \sin(th)^{2} + ph_{x} th_{x} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th) + ph_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(th)^{2} = 0,\quad J ph_{t}^{2} \sin(2 th)/2 - J th_{tt} - b th_{t} - ph_{x}^{2} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) = 0$ | 5 | 3 | (0, 0, cos(ph), -sin(ph) cos(th)/sin(th)), (0, 0, sin(ph), cos(ph) cos(th)/sin(th)) |
| CRC 2, 18.1 case 2.3 | $-b ph_{t} \sin(th)^{2} + ph_{x} th_{x} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th) + ph_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(th)^{2} = 0,\quad -b th_{t} - ph_{x}^{2} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) = 0$ | 6 | 4 | (0, 0, cos(ph), -sin(ph) cos(th)/sin(th)), (0, 0, sin(ph), cos(ph) cos(th)/sin(th)) |
| EqWorld 1.4.2 | $a k (a^{2} + b^{2})^{2} + a_{xx} - b_{t} = 0,\quad a_{t} + b k (a^{2} + b^{2})^{2} + b_{xx} = 0$ | 6 | 5 | (t x, t<sup>2</sup>, -a t/2 - b x<sup>2</sup>/4, a x<sup>2</sup>/4 - b t/2) |
| Baumann p. 181 | $a e^{u} + u'/x + u'' = 0$ | 2 | 1 | (x (1 - log(x)), 2 log(x)) |
| Baumann p. 185 | $-a u'^{2} + u'' = 0$ | 8 | 4 | (0, x e<sup>a u</sup>/a), (-e<sup>-a u</sup>/a, 0), (x e<sup>-a u</sup>, -e<sup>-a u</sup>/a) ... |
| Baumann p. 196 | $-w^{3} + 4 w^{2} w'' + 2 w - 4 w' = 0$ | 2 | 1 | (2 e<sup>t</sup>, w e<sup>t</sup>) |
| Baumann p. 297 | $6 u u_{x} + u_{t} + u_{xxx} + u/(2 t) = 0$ | 4 | 2 | (√t x/2, t<sup>3/2</sup>, (-24 t u + x)/(24 √t)), (2 √t, 0, 1/(6 √t)) |
| Baumann p. 298 | $6 u u_{x} + u_{t} + u_{xxx} + u/t = 0$ | 3 | 2 | (log(t), 0, 1/(6 t)) |
| Baumann p. 298: KdV with slowly varying coefficients | $u u_{x} A(e t) + u_{t} + u_{xxx} B(e t) = 0$ | 2 | 1 | – |
| Hydon Exercise 3.5 | $6 y - 7 y' + y''' = 0$ | 5 | 2 | (0, e<sup>x</sup>), (0, e<sup>2 x</sup>), (0, e<sup>-3 x</sup>) |
| Hydon Exercise 6.6 | $-y'^{3} (y^{2}/2 + 1) + y''' - 3 y''^{2}/(2 y') = 0$ | 6 | 3 | – |
| Bluman-Anco (3.413) | $y'' - (y'^{2} + 1) (2 x y' - 2 y)/(x^{2} + y^{2}) = 0$ | 8 | 4 | – |
| Bluman-Anco Exercise 3.5-3 | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | 1 | – |
| Bluman-Kumei Exercise 3.3-3, n = 1 | $-a y' + y'' = 0$ | 8 | 4 | (0, e<sup>a x</sup>), (e<sup>-a x</sup>, 0) |
| Bluman-Kumei Exercise 3.3-3, n = 2 | $-a y'^{2} + y'' = 0$ | 8 | 4 | (0, e<sup>a y</sup>), (e<sup>-a y</sup>, 0) |
| Bluman-Kumei Exercise 3.3-3, n = 3 | $-a y'^{3} + y'' = 0$ | 8 | 6 | – |
| Bluman-Kumei Exercise 3.3-8 | $y'' (x^{2} + y^{2}) + (y'^{2} + 1) (-2 x y' + 2 y) = 0$ | 8 | 4 | – |
| Bluman-Kumei Exercise 3.6-2 | $A x y' + B y + x^{2} y'' = 0$ | 8 | 2 | – |
| Bluman-Kumei Exercise 4.2-13 | $u u_{x} + u_{t} + u_{xxx} + u/(2 t) = 0$ | 4 | 2 | (2 √t, 0, 1/√t), (√t x, 2 t<sup>3/2</sup>, (-2 t u + x/2)/√t) |
| Bluman-Kumei Exercise 4.3-10 | $-2 (\sqrt{v})_{xx}/\sqrt{v} + u_{t} + u_{x}^{2}/2 + 2 v - 2 x = 0,\quad (u_{x} v)_{x} + v_{t} = 0$ | 5 | 4 | (3 t<sup>2</sup> + x, 2 t, 2 t<sup>3</sup> + 6 t x, -2 v) |
| CRC 1, 10.5 | $-(u_{x} e^{u})_{x} - d + u_{t} = 0$ | 4 | 3 | (0, e<sup>-d t</sup>, d e<sup>-d t</sup>) |
| CRC 1, 10.5 | $-(u^{σ} u_{x})_{x} - d u + u_{t} = 0$ | 4 | 3 | (0, e<sup>-d σ t</sup>, d u e<sup>-d σ t</sup>) |
| CRC 1, 10.5 | $-(u_{x}/u^{4/3})_{x} - a/u^{1/3} + u_{t} = 0$ | 5 | 3 | (e<sup>2 √3 √a x/3</sup>, 0, -√3 √a u e<sup>2 √3 √a x/3</sup>), (e<sup>-2 √3 √a x/3</sup>, 0, √3 √a u e<sup>-2 √3 √a x/3</sup>) |
| CRC 1, 10.5 | $-(u_{x}/u^{4/3})_{x} - d u + u_{t} = 0$ | 5 | 4 | (0, e<sup>4 d t/3</sup>, d u e<sup>4 d t/3</sup>) |
| CRC 1, 10.10 | $τ0 u_{tt} + u_{t} - u_{xx} k(u_{x}) = 0$ | 4 | 3 | (0, 0, e<sup>-t/τ0</sup>) |
| CRC 1, 10.10 | $-k0 u_{x}^{n} u_{xx} + τ0 u_{tt} + u_{t} = 0$ | 5 | 4 | – |
| CRC 1, 10.10 | $-k0 u_{xx} e^{m u_{x}} + τ0 u_{tt} + u_{t} = 0$ | 5 | 4 | – |
| CRC 1, 10.11 | $-(lam u_{x}/(μ + u)^{2})_{x} + u_{t} + u_{tt} = 0$ | 4 | 3 | (0, e<sup>-t</sup>, -(μ + u) e<sup>-t</sup>) |
| CRC 1, 11.8 | $-μ u_{xx} + u u_{x} + u_{t} + u/(2 t) = 0$ | 3 | 2 | (2 √t, 0, 1/√t) |
| CRC 1, 11.8 | $-μ u_{xx} + u u_{x} + u_{t} + u/t = 0$ | 3 | 2 | (log(t), 0, 1/t) |
| Gabel et al. 12 | $-(u_{x} e^{u})_{x} + u_{t} - 1 = 0$ | 4 | 3 | (0, e<sup>-t</sup>, e<sup>-t</sup>) |
| Gabel et al. 13 | $-(u_{x} e^{u})_{x} + u_{t} + 1 = 0$ | 4 | 3 | (0, e<sup>t</sup>, -e<sup>t</sup>) |
| Ko, Kim, Lee | $u u_{x} + u_{t} e^{-t/t0} + u_{xxx} = 0$ | 4 | 2 | (0, e<sup>-t/t0</sup>, 0), (t0 (e<sup>t/t0</sup> - 1), 0, 1), (x, 3 t0 (1 - e<sup>-t/t0</sup>), -2 u) |
| Ko, Kim, Lee | $u u_{x} + u/(2 t + 2) + u_{t} + u_{xxx} = 0$ | 4 | 2 | (2 √(t + 1), 0, 1/√(t + 1)), (x √(t + 1)/2, (t + 1)<sup>3/2</sup>, (-u (4 t + 4) + x)/(4 √(t + 1))) |
| EqWorld 1.1.6 | $-a w \log(w) + w_{t} - w_{xx} = 0$ | 4 | 2 | (0, 0, w e<sup>a t</sup>), (e<sup>a t</sup>, 0, -a w x e<sup>a t</sup>/2) |
| EqWorld 1.2.2 | $-(w^{m} w_{x})_{x} a - b w + w_{t} = 0$ | 4 | 3 | (0, e<sup>-b m t</sup>, b w e<sup>-b m t</sup>) |
| EqWorld 4.1.2 | $a w_{y}/y + b w_{x} w_{xx} + w_{yy} = 0$ | 5 | 4 | (0, 0, y<sup>1 - a</sup>) |
| EqWorld 5.1.2 | $-6 w w_{x} + w_{t} + w_{xxx} + w/(2 t) = 0$ | 4 | 2 | (√t x/2, t<sup>3/2</sup>, (-24 t w - x)/(24 √t)), (2 √t, 0, -1/(6 √t)) |
| PINNacle Poisson1D | $u'' + \sin(x) = 0$ | 8 | 2 | (1, cos(x)), (0, u - sin(x)), (x, x cos(x)) ... |
| Cherniha, King, Kovalenko 5 | $-e_{1} u^{k + 1} - e_{2} u + u_{t} - u_{x}^{k} u_{xx} = 0$ | 3 | 2 | (0, e<sup>-e<sub>2</sub> k t</sup>, e<sub>2</sub> u e<sup>-e<sub>2</sub> k t</sup>) |
| Cherniha, King, Kovalenko 10 | $-e_{2} u + u_{t} - u_{x}^{k} u_{xx} = 0$ | 5 | 3 | (0, e<sup>-e<sub>2</sub> k t</sup>, e<sub>2</sub> u e<sup>-e<sub>2</sub> k t</sup>), (0, 0, e<sup>e<sub>2</sub> t</sup>) |
| AIMS 2026 I-(2) | $-(u^{m} u_{x}^{n})_{x} - e_{2} u^{m + n} + e_{3} u/(m + n - 1) + u_{t} = 0$ | 3 | 2 | (0, e<sup>e<sub>3</sub> t</sup>, -e<sub>3</sub> u e<sup>e<sub>3</sub> t</sup>/(m + n - 1)) |
| AIMS 2026 I-(3) | $-(u^{1 - n} u_{x}^{n})_{x} - e_{2} u \log(u) + u_{t} = 0$ | 3 | 2 | (0, 0, u e<sup>e<sub>2</sub> t</sup>) |
| AIMS 2026 I-(4) | $-(u^{m} u_{x}^{n})_{x} - e_{2} u + u_{t} = 0$ | 4 | 3 | (0, e<sup>e<sub>2</sub> t (-m - n + 1)</sup>, e<sub>2</sub> u e<sup>e<sub>2</sub> t (-m - n + 1)</sup>) |
| AIMS 2026 II-(2) | $-(u_{x}^{n} e^{u})_{x} - e_{2} e^{u} + e_{3} + u_{t} = 0$ | 3 | 2 | (0, e<sup>e<sub>3</sub> t</sup>, -e<sub>3</sub> e<sup>e<sub>3</sub> t</sup>) |
| BGL 5.3-3 | $-f_{0} t^{2} (u_{xxx}/u_{x}^{3} - 3 u_{xx}^{2}/(2 u_{x}^{4})) - g0 + u_{t} = 0$ | 6 | 5 | (0, t<sup>-2</sup>, g0/t<sup>2</sup>) |
| Vaneeva, Bihlo, Popovych 14b | $-ε u_{xx}/u^{4} - ε1/u^{3} - u + u_{tt} = 0$ | 4 | 2 | (0, e<sup>2 t</sup>, u e<sup>2 t</sup>), (0, e<sup>-2 t</sup>, -u e<sup>-2 t</sup>) |
| Vaneeva, Bihlo, Popovych 14c | $-ε u_{xx}/u^{4} - ε1/u^{3} + u + u_{tt} = 0$ | 4 | 2 | (0, cos(2 t), -u sin(2 t)), (0, sin(2 t), u cos(2 t)) |
| Vaneeva, Bihlo, Popovych 15b | $-ε u_{xx}/u^{4} - ν/(u^{3} x^{2}) - u + u_{tt} = 0$ | 4 | 2 | (0, e<sup>2 t</sup>, u e<sup>2 t</sup>), (0, e<sup>-2 t</sup>, -u e<sup>-2 t</sup>) |
| Vaneeva, Bihlo, Popovych 15c | $-ε u_{xx}/u^{4} - ν/(u^{3} x^{2}) + u + u_{tt} = 0$ | 4 | 2 | (0, cos(2 t), -u sin(2 t)), (0, sin(2 t), u cos(2 t)) |
| Vaneeva, Bihlo, Popovych 18b | $-ε1 u^{q} e^{-2 x} + u_{tt} - u_{xx} = 0$ | 4 | 2 | (e<sup>t + x</sup>, e<sup>t + x</sup>, 0), (-e<sup>-t + x</sup>, e<sup>-t + x</sup>, 0) |
| Vaneeva, Bihlo, Popovych 18c | $-ε1 u^{q} e^{-2 x} + u_{tt} + u_{xx} = 0$ | 4 | 2 | (-e<sup>x</sup> sin(t), e<sup>x</sup> cos(t), 0), (e<sup>x</sup> cos(t), e<sup>x</sup> sin(t), 0) |
| Vaneeva, Bihlo, Popovych 19b | $-ε u_{xx}/u^{4} - u + u_{tt} = 0$ | 5 | 3 | (0, e<sup>2 t</sup>, u e<sup>2 t</sup>), (0, e<sup>-2 t</sup>, -u e<sup>-2 t</sup>) |
| Vaneeva, Bihlo, Popovych 19c | $-ε u_{xx}/u^{4} + u + u_{tt} = 0$ | 5 | 3 | (0, cos(2 t), -u sin(2 t)), (0, sin(2 t), u cos(2 t)) |
| Popovych, Ivanova 2.5c | $-(u_{x} e^{u})_{x} + u_{t}/x - u_{x} = 0$ | 3 | 2 | (-x e<sup>-t</sup>, e<sup>-t</sup>, 0) |
| Popovych, Ivanova 2.6b | $-(u_{x} e^{u})_{x} + u_{t} e^{-2 x} - u_{x} e^{u} = 0$ | 4 | 3 | (e<sup>x</sup>, 0, 0) |
| Popovych, Ivanova 2.6c | $-(u_{x} e^{u})_{x} + u_{t} e^{-2 x}/(g + e^{-x})^{3} - u_{x} e^{u} = 0$ | 4 | 2 | ((g + e<sup>-x</sup>) e<sup>x</sup>, 0, 1), (-(g + e<sup>-x</sup>)<sup>2</sup> e<sup>x</sup>, 0, g + e<sup>-x</sup>) |
| Popovych, Ivanova 3.5c | $-(u^{μ} u_{x})_{x} + u_{t}/x - u_{x} = 0$ | 3 | 2 | (-x e<sup>-t</sup>, e<sup>-t</sup>, 0) |
| Popovych, Ivanova 3.6b | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{t} e^{-2 x} = 0$ | 4 | 3 | (e<sup>x</sup>, 0, 0) |
| Popovych, Ivanova 3.6d | $-(u_{x}/u)_{x} + u_{t} e^{g e^{-x} - 2 x} - u_{x}/u = 0$ | 4 | 2 | (e<sup>x</sup>, 0, g u), (-1, 2 t, -g u e<sup>-x</sup>) |
| Popovych, Ivanova 3.6f | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{t} e^{-2 x}/(g + e^{-x})^{(3 μ + 4)/(μ + 1)} = 0$ | 4 | 1 | ((g + e<sup>-x</sup>) (μ + 1) e<sup>x</sup>, t (μ + 2), 0), ((g + e<sup>-x</sup>)<sup>2</sup> (-μ - 1) e<sup>x</sup>, 0, u (g + e<sup>-x</sup>)) |
| Popovych, Ivanova 3.6g | $-(u_{x}/u^{3/2})_{x} + u_{t}/x - u_{x} = 0$ | 4 | 2 | (-x e<sup>-t</sup>, e<sup>-t</sup>, 0), (x<sup>2</sup> e<sup>t</sup>, 0, -2 u x e<sup>t</sup>) |
| Popovych, Ivanova 3.7b | $-(u_{x}/u^{4/3})_{x} + u_{t} e^{-2 x} - u_{x}/u^{4/3} = 0$ | 5 | 3 | (e<sup>-x</sup>, 0, 3 u e<sup>-x</sup>), (e<sup>x</sup>, 0, 0) |
| Popovych, Ivanova 4.7b | $-(u_{x}/u^{2})_{x} + u_{t} - u_{x}/u^{2} = 0$ | 4 | 3 | (e<sup>-x</sup>, 0, u e<sup>-x</sup>) |
| Lahno, Zhdanov, Magda I.1 | $b^{2} u \log(u) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u cosh(b x)), (0, 0, u sinh(b x)) |
| Lahno, Zhdanov, Magda I.2 | $-b^{2} u \log(u) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u cos(b x)), (0, 0, u sin(b x)) |
| Lahno, Zhdanov, Magda I.3 | $u_{tt} - u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 3 | (0, 0, u e<sup>-x</sup>) |
| Lahno, Zhdanov, Magda I.4 | $-u \log(u) + u_{tt} - 2 u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u e<sup>-x</sup>), (0, 0, u x e<sup>-x</sup>) |
| Lahno, Zhdanov, Magda I.5 | $-u (b^{2} + 1) \log(u) + u_{tt} - 2 u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u e<sup>-x</sup> cos(b x)), (0, 0, u e<sup>-x</sup> sin(b x)) |
| Lahno, Zhdanov, Magda I.6 | $-u (1 - b^{2}) \log(u) + u_{tt} - 2 u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u e<sup>-x</sup> cosh(b x)), (0, 0, u e<sup>-x</sup> sinh(b x)) |
| Lahno, Zhdanov, Magda I.7 | $-u \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u √x), (0, 0, u √x log(x)) |
| Lahno, Zhdanov, Magda I.8 | $-u (1/4 - b^{2}) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u x<sup>b + 1/2</sup>), (0, 0, u x<sup>1/2 - b</sup>) |
| Lahno, Zhdanov, Magda I.9 | $-u (b^{2} + 1/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u √x cos(b log(x))), (0, 0, u √x sin(b log(x))) |
| Lahno, Zhdanov, Magda I.10 | $u_{tt} - u_{x}/x - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 3 | (0, 0, u log(x)) |
| Lahno, Zhdanov, Magda I.11 | $-n u_{x}/x + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 3 | (0, 0, u x<sup>1 - n</sup>) |
| Lahno, Zhdanov, Magda I.12 | $-n u_{x}/x - u (n - 1)^{2} \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u x<sup>1/2 - n/2</sup>), (0, 0, u x<sup>1/2 - n/2</sup> log(x)) |
| Lahno, Zhdanov, Magda I.13 | $-n u_{x}/x - u (-b^{2} + (n - 1)^{2}) \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u x<sup>b/2 - n/2 + 1/2</sup>), (0, 0, u x<sup>-b/2 - n/2 + 1/2</sup>) |
| Lahno, Zhdanov, Magda I.14 | $-n u_{x}/x - u (b^{2} + (n - 1)^{2}/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u x<sup>1/2 - n/2</sup> cos(b log(x))), (0, 0, u x<sup>1/2 - n/2</sup> sin(b log(x))) |
| Lahno, Zhdanov, Magda II.1 | $-k t u/x^{3} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 3 | (0, 1, -k u/(2 x)) |
| Lahno, Zhdanov, Magda II.2 | $-k t u/x^{3} - u \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -4 k u/(9 x)), (0, 0, u √x), (0, 0, u √x log(x)) |
| Lahno, Zhdanov, Magda II.3 | $-k t u/x^{3} - u (1/4 - b^{2}) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -k u/(x (9/4 - b<sup>2</sup>))), (0, 0, u x<sup>b + 1/2</sup>), (0, 0, u x<sup>1/2 - b</sup>) |
| Lahno, Zhdanov, Magda II.4 | $-k t u/x^{3} + 2 u \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, k u (3 log(x) + 1)/(9 x)), (0, 0, u x<sup>2</sup>), (0, 0, u/x) |
| Lahno, Zhdanov, Magda II.5 | $-k t u/x^{3} - u (b^{2} + 1/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -k u/(x (b<sup>2</sup> + 9/4))), (0, 0, u √x cos(b log(x))), (0, 0, u √x sin(b log(x))) |
| Lahno, Zhdanov, Magda II.6 | $-k t u/x^{3} + u_{tt} - u_{x}/x - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 1, -k u/x), (0, 0, u log(x)) |
| Lahno, Zhdanov, Magda II.7 | $-k t u/x^{3} + u_{tt} - 2 u_{x}/x - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 1, k u (log(x) + 1)/x), (0, 0, u/x) |
| Lahno, Zhdanov, Magda II.8 | $-k t u/x^{3} - n u_{x}/x + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 1, k u/(x (n - 2))), (0, 0, u x<sup>1 - n</sup>) |
| Lahno, Zhdanov, Magda II.9 | $-k t u/x^{3} - u \log(u)/x^{2} + u_{tt} - 3 u_{x}/x - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -k u log(x)<sup>2</sup>/(2 x)), (0, 0, u/x), (0, 0, u log(x)/x) |
| Lahno, Zhdanov, Magda II.10 | $-k t u/x^{3} - n u_{x}/x - u (n - 1)^{2} \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -4 k u/(x (n - 3)<sup>2</sup>)), (0, 0, u x<sup>1/2 - n/2</sup>), (0, 0, u x<sup>1/2 - n/2</sup> log(x)) |
| Lahno, Zhdanov, Magda II.11 | $-k t u/x^{3} - n u_{x}/x - u (-b^{2} + (n - 1)^{2}) \log(u)/(4 x^{2}) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -k u/(x (-b<sup>2</sup>/4 - n + (n - 1)<sup>2</sup>/4 + 2))), (0, 0, u x<sup>b/2 - n/2 + 1/2</sup>), (0, 0, u x<sup>-b/2 - n/2 + 1/2</sup>) |
| Lahno, Zhdanov, Magda II.12 | $-k t u/x^{3} - n u_{x}/x - u (n - 2) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, k u log(x)/(x (3 - n))), (0, 0, u/x), (0, 0, u x<sup>2 - n</sup>) |
| Lahno, Zhdanov, Magda II.13 | $-k t u/x^{3} - n u_{x}/x - u (b^{2} + (n - 1)^{2}/4) \log(u)/x^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 1 | (0, 1, -k u/(x (b<sup>2</sup> - n + (n - 1)<sup>2</sup>/4 + 2))), (0, 0, u x<sup>1/2 - n/2</sup> cos(b log(x))), (0, 0, u x<sup>1/2 - n/2</sup> sin(b log(x))) |
| Lahno, Zhdanov, Magda III.1 | $-k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 3 | (0, 1, -k u x<sup>2</sup>/2) |
| Lahno, Zhdanov, Magda III.2 | $-k t u + u_{tt} - u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 3 | (0, 0, u e<sup>-x</sup>) |
| Lahno, Zhdanov, Magda III.3 | $-b^{2} u \log(u) - k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u cos(b x)), (0, 0, u sin(b x)) |
| Lahno, Zhdanov, Magda III.4 | $b^{2} u \log(u) - k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u cosh(b x)), (0, 0, u sinh(b x)) |
| Lahno, Zhdanov, Magda III.5 | $-k t u - u \log(u)/4 + u_{tt} - u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u e<sup>-x/2</sup>), (0, 0, u x e<sup>-x/2</sup>) |
| Lahno, Zhdanov, Magda III.6 | $-k t u - u (1/4 - b^{2}/4) \log(u) + u_{tt} - u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u e<sup>x (b - 1)/2</sup>), (0, 0, u e<sup>x (-b - 1)/2</sup>) |
| Lahno, Zhdanov, Magda III.7 | $-k t u - u (b^{2} + 1/4) \log(u) + u_{tt} - u_{x} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | 2 | (0, 0, u e<sup>-x/2</sup> cos(b x)), (0, 0, u e<sup>-x/2</sup> sin(b x)) |
| Lahno, Zhdanov, Magda (5.9) | $-lam u^{m + 1} e^{-m t} + u_{tx} = 0$ | 4 | 3 | (e<sup>m t</sup>, 0, 0) |
| Lahno, Zhdanov, Magda (5.10) | $-lam e^{t} e^{u e^{-t}} + u_{tx} = 0$ | 3 | 2 | (0, x, -e<sup>t</sup>) |
| Lahno, Zhdanov, Magda Table I, 7 | $-lam u^{m + 1} x^{-m - 2} + u_{tx} = 0$ | 4 | 3 | (0, x<sup>m + 2</sup>, 0) |
| Zhdanov 2005, dimension 5 | $u^{2}/x^{2} - u u_{x}/x + 2 u/x^{2} + u_{t} - u_{xx} = 0$ | 5 | 3 | (1, 0, (u + 2)/x), (t, 0, (t u + 2 t - x<sup>2</sup>)/x) |
| Kamke 1.518 | $y'^{3} - (-a + y)^{2} (-b + y)^{2} = 0$ | 3 | 1 | – |
| Kamke 1.521 | $x y' - y + y'^{3} = 0$ | 3 | 1 | – |
| Kamke 1.522 | $y + y'^{3} + y' (-x - 5) = 0$ | 3 | 1 | – |
| Kamke 1.527 | $-x y^{4} y' - y^{5} + y'^{3} = 0$ | 3 | 1 | – |
| Kamke 1.533 | $a + x y'^{3} - y y'^{2} = 0$ | 3 | 1 | – |
| Kamke 1.537 | $-2 x^{5} y + x^{3} y'^{3} - 3 x^{2} y y'^{2} - y^{3} + y' (x^{6} + 3 x y^{2}) = 0$ | 3 | 1 | – |
| Kamke 1.541 | $2 x y' + y^{2} y'^{3} - y = 0$ | 3 | 1 | – |
| Kamke 1.542 | $2 x y' + 16 y^{2} y'^{3} - y = 0$ | 3 | 1 | – |
| Kamke 1.543 | $-x^{2} y + x y^{2} y'^{3} + x y' (x^{2} + 1) - y^{3} y'^{2} = 0$ | 3 | 0 | – |
| Kamke 1.544 | $x^{7} y^{2} y'^{3} + 3 x^{5} y^{4} y' - x^{4} y^{5} - y'^{2} (3 x^{6} y^{3} - 1) = 0$ | 3 | 1 | – |
| Kamke 1.545 | $y'^{4} - (-a + y)^{3} (-b + y)^{2} = 0$ | 3 | 1 | – |
| Kamke 1.548 | $y'^{6} - (-a + y)^{4} (-b + y)^{3} = 0$ | 3 | 1 | – |
| Kamke 3.1 | $-λ y + y''' = 0$ | 5 | 2 | – |
| Kamke 3.2 | $a x^{3} y - b x + y''' = 0$ | 4 | 0 | – |
| Kamke 3.4 | $-4 y + 3 y' + y''' = 0$ | 5 | 2 | – |
| Kamke 3.6 | $2 a x y' + a y + y''' = 0$ | 7 | 1 | – |
| Kamke 3.7 | $-a b y - x^{2} y'' + x y' (a + b - 1) + y''' = 0$ | 4 | 1 | – |
| Kamke 3.16 | $10 y - 3 y' - 2 y'' + y''' = 0$ | 5 | 2 | – |
| Kamke 3.21 | $a^{3} x^{3} y + 3 a^{2} x^{2} y' + 3 a x y'' + y''' = 0$ | 7 | 2 | – |
| Kamke 3.27 | $-3 y - 11 y' - 8 y'' + 4 y''' + 18 e^{x} = 0$ | 5 | 1 | – |
| Kamke 3.29 | $x y + x y''' + 3 y'' = 0$ | 5 | 1 | – |
| Kamke 3.30 | $-a x^{2} y + x y''' + 3 y'' = 0$ | 4 | 1 | – |
| Kamke 3.31 | $-a y - x y' + x y''' + y'' (a + b) = 0$ | 4 | 1 | – |
| Kamke 3.32 | $x y''' + y (x - 1) - y' (-2 v + x - 1) - y'' (2 v + x) = 0$ | 4 | 1 | – |
| Kamke 3.33 | $4 x y' + x y''' + 2 y + y'' (x^{2} - 3) = 0$ | 4 | 1 | – |
| Kamke 3.34 | $a x y - b + 2 x y''' + 3 y'' = 0$ | 4 | 0 | – |
| Kamke 3.35 | $2 x y''' + y (1 - 2 ν) + y' (6 ν + 2 x - 5) - y'' (4 ν + 4 x - 4) = 0$ | 4 | 1 | – |
| Kamke 3.37 | $-x y'' (x - 2) + x y''' (x - 2) + 2 y - 2 y' = 0$ | 4 | 2 | – |
| Kamke 3.38 | $-8 x y' + 8 y + y''' (2 x - 1) = 0$ | 4 | 2 | – |
| Kamke 3.39 | $2 y' + y'' (x + 4) + y''' (2 x - 1) = 0$ | 4 | 2 | – |
| Kamke 3.40 | $a x^{2} y + x^{2} y''' - 6 y' = 0$ | 4 | 1 | – |
| Kamke 3.41 | $x^{2} y''' - y + y'' (x + 1) = 0$ | 4 | 1 | – |
| Kamke 3.42 | $x^{2} y''' - x y'' + y' (x^{2} + 1) = 0$ | 4 | 2 | – |
| Kamke 3.45 | $x^{2} y''' + 3 x y + 4 x y'' + y' (x^{2} + 2) = 0$ | 4 | 1 | – |
| Kamke 3.47 | $x^{2} y''' + 6 x y'' + 6 y' = 0$ | 7 | 4 | – |
| Kamke 3.48 | $a x^{2} y + x^{2} y''' + 6 x y'' + 6 y' = 0$ | 5 | 1 | – |
| Kamke 3.49 | $3 p y' (3 q + 1) - x^{2} y + x^{2} y''' - x y'' (3 p + 3 q) = 0$ | 4 | 1 | – |
| Kamke 3.50 | $-2 a x y + x^{2} y''' - x y'' (2 n + 2) + y' (a x^{2} + 6 n) = 0$ | 4 | 2 | – |
| Kamke 3.51 | $x^{2} y''' + y (ν^{2} + x^{2} - 2 x - 0.25) - y' (ν^{2} + x^{2} - 0.25) - y'' (x^{2} - 2 x) = 0$ | 4 | 1 | – |
| Kamke 3.53 | $x^{2} y''' + y (ν^{2} - 0.25) + y' (-ν^{2} + x^{2} - 2 x + 0.25) - y'' (2 x^{2} - 2 x) = 0$ | 4 | 1 | – |
| Kamke 3.54 | $2 x^{2} y + x^{2} y''' - y' (2 x^{3} - 6) - y'' (x^{4} - 6 x) = 0$ | 4 | 1 | – |
| Kamke 3.56 | $-2 x y - 2 x y'' + y' (x^{2} + 2) + y''' (x^{2} + 2) = 0$ | 4 | 2 | – |
| Kamke 3.57 | $a y + 2 x y''' (x - 1) + y' (2 a x + b) + y'' (6 x - 3) = 0$ | 7 | 1 | – |
| Kamke 3.58 | $4 x^{2} y''' + 2 y + y' (4 x + 4) + y'' (x^{2} + 14 x - 1) = 0$ | 4 | 1 | – |
| Kamke 3.60 | $x^{3} y''' + x y' (1 - ν^{2}) + y (a x^{3} + ν^{2} - 1) = 0$ | 4 | 1 | – |
| Kamke 3.61 | $x^{3} y''' + y (4 ν^{2} - 1) + y' (4 x^{3} + x (1 - 4 ν^{2})) = 0$ | 7 | 1 | – |
| Kamke 3.63 | $x^{3} y''' - 6 x^{3} (x - 1) \log(x) + x^{3} (x + 8) + 3 x^{2} y'' - 2 x y' + 2 y = 0$ | 5 | 1 | – |
| Kamke 3.64 | $x^{3} y''' + 3 x^{2} y'' + x y' (1 - a^{2}) = 0$ | 7 | 3 | – |
| Kamke 3.65 | $x^{3} y''' - 4 x^{2} y'' + x y' (x^{2} + 8) - y (2 x^{2} + 8) = 0$ | 4 | 2 | – |
| Kamke 3.66 | $x^{3} y''' + 6 x^{2} y'' + y (a x^{3} - 12) = 0$ | 4 | 1 | – |
| Kamke 3.68 | $x^{3} y''' + x^{2} y'' (x + 3) + x y' (5 x - 30) + y (4 x + 30) = 0$ | 4 | 1 | – |
| Kamke 3.70 | $x y''' (x^{2} + 1) - 12 y + y'' (6 x^{2} + 3) = 0$ | 4 | 2 | – |
| Kamke 3.71 | $x^{2} y''' (x + 3) - x y'' (3 x + 6) - 6 y + y' (6 x + 6) = 0$ | 5 | 4 | – |
| Kamke 3.73 | $x^{3} y''' (x + 1) - x^{2} y'' (4 x + 2) + x y' (10 x + 4) - y (12 x + 4) = 0$ | 4 | 2 | – |
| Kamke 3.74 | $4 x^{4} y''' - 4 x^{3} y'' + 4 x^{2} y' - 1 = 0$ | 5 | 3 | – |
| Kamke 3.75 | $x^{3} y''' (x^{2} + 1) - x^{2} y'' (4 x^{2} + 2) + x y' (10 x^{2} + 4) - y (12 x^{2} + 4) = 0$ | 4 | 2 | – |
| Kamke 3.76 | $x^{6} y''' + x^{2} y'' - 2 y = 0$ | 4 | 2 | – |
| Kamke 3.77 | $a y + x^{6} y''' + 6 x^{5} y'' = 0$ | 4 | 1 | – |
| Kamke 6.32 | $2 a^{2} y + a y^{2} - y^{3} + y' (3 a + y) + y'' = 0$ | 2 | 1 | – |
| Kamke 6.78 | $x y'' - y' (1 - y) = 0$ | 2 | 1 | – |
| Kamke 6.93 | $-a (x y' - y)^{2} + x^{3} y'' = 0$ | 8 | 3 | – |
| Kamke 6.97 | $x^{4} y'' - x y' (x^{2} + 2 y) + 4 y^{2} = 0$ | 2 | 1 | – |
| Kamke 6.99 | $x^{4} y'' + (x y' - y)^{3} = 0$ | 8 | 2 | – |
| Kamke 6.107 | $-a + y y'' + y'^{2} = 0$ | 8 | 3 | – |
| Kamke 6.117 | $a y y' + b y^{2} + y y'' - y'^{2} = 0$ | 8 | 2 | – |
| Kamke 6.124 | $-y^{2} + 3 y y' + y y'' - 3 y'^{2} = 0$ | 8 | 2 | – |
| Kamke 6.125 | $-a y'^{2} + y y'' = 0$ | 8 | 4 | – |
| Kamke 6.128 | $a y'^{2} + b y y' + c y^{2} + d y^{1 - a} + y y'' = 0$ | 8 | 1 | – |
| Kamke 6.134 | $y' (2 y' + 2) + y'' (x - y) = 0$ | 8 | 3 | – |
| Kamke 6.135 | $y'' (x - y) - (y' + 1) (y'^{2} + 1) = 0$ | 8 | 3 | – |
| Kamke 6.150 | $2 y y'' - 3 y'^{2} = 0$ | 8 | 4 | – |
| Kamke 6.151 | $-4 y^{2} + 2 y y'' - 3 y'^{2} = 0$ | 8 | 2 | – |
| Kamke 6.157 | $3 y y'' - 5 y'^{2} = 0$ | 8 | 4 | – |
| Kamke 6.164 | $n y y'' - y'^{2} (n - 1) = 0$ | 8 | 4 | – |
| Kamke 6.168 | $c y'^{2} + y'' (a y + b) = 0$ | 8 | 4 | – |
| Kamke 6.169 | $x y y'' + x y'^{2} - y y' = 0$ | 8 | 2 | – |
| Kamke 6.170 | $a y y' + x y y'' + x y'^{2} + f(x) = 0$ | 8 | 0 | (0, 1/y), (0, x<sup>1 - a</sup>/y) |
| Kamke 6.173 | $a y y' + x y y'' + 2 x y'^{2} = 0$ | 8 | 2 | – |
| Kamke 6.174 | $x y y'' - 2 x y'^{2} + y' (y + 1) = 0$ | 2 | 1 | – |
| Kamke 6.175 | $a y y' + x y y'' - 2 x y'^{2} = 0$ | 8 | 3 | – |
| Kamke 6.176 | $x y y'' - 4 x y'^{2} + 4 y y' = 0$ | 8 | 2 | – |
| Kamke 6.178 | $x y'^{2} + x y'' (x + y) - y + y' (x - y) = 0$ | 8 | 2 | – |
| Kamke 6.179 | $2 x y y'' - x y'^{2} + y y' = 0$ | 8 | 2 | – |
| Kamke 6.180 | $-2 x^{2} y'^{2} + x^{2} y'' (y - 1) - 2 x y' (y - 1) - 2 y (y - 1)^{2} = 0$ | 8 | 3 | – |
| Kamke 6.181 | $x^{2} y'' (x + y) - (x y' - y)^{2} = 0$ | 8 | 3 | – |
| Kamke 6.182 | $a (x y' - y)^{2} + x^{2} y'' (x - y) = 0$ | 8 | 3 | – |
| Kamke 6.183 | $2 x^{2} y y'' - x^{2} (y'^{2} + 1) + y^{2} = 0$ | 3 | 1 | – |
| Kamke 6.184 | $a x^{2} y y'' + b x^{2} y'^{2} + c x y y' + d y^{2} = 0$ | 8 | 2 | – |
| Kamke 6.185 | $-a y^{2} (x + 2) + x y y'' (x + 1)^{2} - x y'^{2} (x + 1)^{2} + 2 y y' (x + 1)^{2} = 0$ | 8 | 2 | – |
| Kamke 6.186 | $-12 x^{2} y y' + 3 x y^{2} + y y'' (8 - 8 x^{3}) - y'^{2} (4 - 4 x^{3}) = 0$ | 8 | 1 | – |
| Kamke 6.191 | $y'^{2} (1 - 2 y) + y'' (y^{2} + 1) = 0$ | 8 | 3 | – |
| Kamke 6.192 | $-3 y y'^{2} + y'' (y^{2} + 1) = 0$ | 8 | 2 | – |
| Kamke 6.193 | $-y'^{3} (2 x - 2 y^{2}) + y' (4 y y' + 1) + y'' (x + y^{2}) = 0$ | 8 | 3 | – |
| Kamke 6.194 | $y'' (x^{2} + y^{2}) - (y'^{2} + 1) (x y' - y) = 0$ | 8 | 2 | – |
| Kamke 6.195 | $y'' (x^{2} + y^{2}) - (2 y'^{2} + 2) (x y' - y) = 0$ | 8 | 4 | – |
| Kamke 6.206 | $-x y' (a^{2} - y^{2}) + y y'^{2} (a^{2} - x^{2}) + y'' (a^{2} - x^{2}) (a^{2} - y^{2}) = 0$ | 8 | 0 | – |
| Kamke 6.208 | $x^{3} y^{2} y'' + (x + y) (x y' - y)^{3} = 0$ | 8 | 1 | – |
| Kamke 6.210 | $y y'' (y^{2} + 1) + y'^{2} (1 - 3 y^{2}) = 0$ | 8 | 2 | – |
| Kamke 6.214 | $y'^{2} (a/2 - 6 y^{2}) + y'' (-a y - b + 4 y^{3}) = 0$ | 8 | 2 | – |
| Kamke 6.244 | $-4 x y (x y' - y)^{3} + (x^{2} y y'' - x^{2} y'^{2} + y^{2})^{2} = 0$ | 3 | 1 | – |
| Kamke 7.8 | $4 y^{2} y''' - 18 y y' y'' + 15 y'^{3} = 0$ | 7 | 4 | – |
| Kamke 7.9 | $9 y^{2} y''' - 45 y y' y'' + 40 y'^{3} = 0$ | 7 | 4 | – |
| EqWorld ODE 3.3 | $-a/y^{3} + y f(x) + y'' = 0$ | 3 | 0 | – |
| EqWorld ODE 3.4 | $y'' - f(a y + b x + c) = 0$ | 1 | 0 | – |
| EqWorld ODE 3.5 | $y'' - f(a x^{2} + b x + c + y) = 0$ | 1 | 0 | – |
| EqWorld ODE 3.6 | $y'' - f(y/x)/x = 0$ | 1 | 0 | – |
| EqWorld ODE 3.7 | $y'' - f(y/x)/x^{3} = 0$ | 1 | 0 | – |
| EqWorld ODE 3.8 | $y'' - f(y/\sqrt{x})/x^{3/2} = 0$ | 1 | 0 | – |
| EqWorld ODE 3.9 | $-x^{k - 2} f(y/x^{k}) + y'' = 0$ | 1 | 0 | – |
| EqWorld ODE 3.10 | $y'' - y f(x^{n} y^{m})/x^{2} = 0$ | 1 | 0 | – |
| EqWorld ODE 3.11 | $y'' - f(y/\sqrt{a x^{2} + b x + c})/(a x^{2} + b x + c)^{3/2} = 0$ | 1 | 0 | – |
| EqWorld ODE 3.12 | $y'' - f(y e^{a x}) e^{-a x} = 0$ | 1 | 0 | – |
| EqWorld ODE 3.13 | $-y f(y^{m} e^{a x}) + y'' = 0$ | 1 | 0 | – |
| EqWorld ODE 3.14 | $y'' - f(x^{n} e^{a y})/x^{2} = 0$ | 1 | 0 | – |
| EqWorld ODE 3.15 | $-ψ''(x) y/ψ(x) + y'' - f(y/ψ(x))/ψ(x)^{3} = 0$ | 1 | 0 | (ψ(x)<sup>2</sup>, y D(ψ(x), x) ψ(x)) |
| EqWorld ODE 3.20 | $-a y' + y'' - f(y) e^{2 a x} = 0$ | 1 | 0 | (e<sup>-a x</sup>, 0) |
| EqWorld ODE 3.22 | $y' (-al - f(y) e^{al x}) + y'' = 0$ | 1 | 0 | (e<sup>-al x</sup>, 0) |
| EqWorld ODE 3.23 | $-n y' + x y'' - x^{2 n + 1} f(y) = 0$ | 1 | 0 | (x<sup>-n</sup>, 0) |
| EqWorld ODE 3.25 | $x y'' - y' (k + x^{k} f(y) - 1) = 0$ | 1 | 0 | (x/x<sup>k</sup>, 0) |
| EqWorld ODE 3.27 | $a x y' + y'' (a x^{2} + b) + f(y) = 0$ | 1 | 0 | (√(a x<sup>2</sup> + b), 0) |
| EqWorld ODE 3.29 | $x y'' - x^{n - 1} f(x^{n} y) + y' (n + 1) = 0$ | 1 | 0 | (-x/(n x<sup>n</sup>), y/x<sup>n</sup>) |
| EqWorld ODE 3.30 | $g'(x) y'/2 + y'' g(x) - f(y) = 0$ | 1 | 0 | (√(g(x)), 0) |
| EqWorld ODE 3.31 | $a y' + y'' - f(y e^{a x}) e^{a x} = 0$ | 1 | 0 | (-e<sup>-a x</sup>/a, y e<sup>-a x</sup>) |
| EqWorld ODE 3.32 | $x y'' - y' f(x^{n} e^{a y}) = 0$ | 1 | 0 | – |
| EqWorld ODE 3.33 | $x^{2} y'' + x y' - f(x^{n} e^{a y}) = 0$ | 1 | 0 | – |
| EqWorld ODE 3.34 | $y y' f(x) + y y'' + y'^{2} + g(x) = 0$ | 8 | 0 | (0, 1/y) |
| EqWorld ODE 3.35 | $y^{2} g(x) + y y' f(x) + y y'' - y'^{2} = 0$ | 8 | 1 | – |
| EqWorld ODE 3.36 | $a y^{4 n - 2} - n y'^{2} + y^{2} f(x) + y y'' = 0$ | 3 | 0 | – |
| EqWorld ODE 3.37 | $-n y'^{2} + y^{2} f(x) + y y'' + y^{n + 1} g(x) = 0$ | 8 | 0 | – |
| EqWorld ODE 3.38 | $a y'^{2} + y^{2} g(x) + y y' f(x) + y y'' = 0$ | 8 | 1 | – |
| EqWorld ODE 3.40 | $-a y'^{2} + y'' + f(x) e^{a y} + g(x) = 0$ | 8 | 0 | – |
| EqWorld ODE 3.41 | $-a y'^{2} + b e^{4 a y} + y'' + f(x) = 0$ | 3 | 0 | – |
| EqWorld ODE 3.42 | $a y'^{2} - y'/2 + y'' - f(y) e^{x} = 0$ | 1 | 0 | (e<sup>-x/2</sup>, 0) |
| EqWorld ODE 3.43 | $al y'^{2} - y' (be + f(y) e^{be x}) + y'' = 0$ | 1 | 0 | (e<sup>-be x</sup>, 0) |
| EqWorld ODE 3.45 | $y'^{2} f(y) - y'/2 + y'' - g(y) e^{x} = 0$ | 1 | 0 | (e<sup>-x/2</sup>, 0) |
| EqWorld ODE 3.46 | $-x y'^{3} f(y) + y'' = 0$ | 8 | 1 | – |
| EqWorld ODE 3.47 | $-y'^{2} f(y) - y' g(x) + y'' = 0$ | 8 | 0 | – |
| EqWorld ODE 3.48 | $y'' - f(x) g(x y' - y) = 0$ | 1 | 0 | – |
| EqWorld ODE 3.49 | $y'' - y f(x y'/y)/x^{2} = 0$ | 2 | 0 | – |
| EqWorld ODE 3.50 | $g'(x) y'/2 + y'' g(x) - f(y) h(y' √(g(x))) = 0$ | 1 | 0 | (√(g(x)), 0) |
| CRC 2, 8.16.1 (8.385) | $b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) - f(u_{t}^{2} - u_{x}^{2} - u_{y}^{2})/u = 0$ | 7 | 4 | – |
| CRC 2, 8.16.1 (8.386) | $b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) - f(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) = 0$ | 7 | 4 | – |
| CRC 2, 8.16.1 (8.390) | $u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy} + (u_{tt} - u_{xx} - u_{yy}) a(u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) = 0$ | 8 | 5 | – |
| CRC 2, 9.3.1, glacier case 2 | $-(H^{2} Φ(H ((A \sqrt{x})_{x} + H_{x})))_{x} - C + H_{t} = 0$ | 2 | 1 | – |
| CRC 2, 9.3.1, glacier case 2, A = 0 | $-(H^{2} Φ(H ((0)_{x} + H_{x})))_{x} - C + H_{t} = 0$ | 3 | 2 | – |
| CRC 2, 9.3.1, glacier case 6 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} - C H^{2 α + 2} - H d/(2 α + 1) + H_{t} = 0$ | 3 | 2 | (0, e<sup>-d t</sup>/d, H e<sup>-d t</sup>/(2 α + 1)) |
| CRC 2, 9.3.1, glacier case 6, C = 0 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} - H d/(2 α + 1) + H_{t} = 0$ | 4 | 3 | (0, e<sup>-d t</sup>/d, H e<sup>-d t</sup>/(2 α + 1)) |
| CRC 2, 9.8, soil water II.1, C != 0 | $-(u_{x} e^{u})_{x} - (u_{z} e^{u})_{z} - A u_{z} e^{u} - Bc e^{u} - C + u_{t} = 0$ | 4 | 3 | (e<sup>-C t</sup>, 0, 0, C e<sup>-C t</sup>) |
| CRC 2, 9.8, soil water II.1, C = 0, B = A<sup>2</sup>/4 | $-(u_{x} e^{u})_{x} - (u_{z} e^{u})_{z} - A^{2} e^{u}/4 - A u_{z} e^{u} + u_{t} = 0$ | 6 | 4 | (0, e<sup>-A z/4</sup> sin(A x/4), -e<sup>-A z/4</sup> cos(A x/4), A e<sup>-A z/4</sup> cos(A x/4)/2), (0, e<sup>-A z/4</sup> cos(A x/4), e<sup>-A z/4</sup> sin(A x/4), -A e<sup>-A z/4</sup> sin(A x/4)/2) |
| CRC 2, 9.8, soil water III.1, C != 0 | $-(u^{s} u_{x})_{x} - (u^{s} u_{z})_{z} - A u^{s} u_{z} - Bc u^{s + 1} + C u/s + u_{t} = 0$ | 4 | 3 | (e<sup>C t</sup>, 0, 0, -C u e<sup>C t</sup>/s) |
| CRC 2, 9.8, soil water V.3 | $-A u_{z} \log(u) - u (Bc \log(u) + C) + u_{t} - u_{xx} - u_{zz} = 0$ | 4 | 3 | (0, 0, e<sup>Bc t</sup>, -Bc u e<sup>Bc t</sup>/A) |
| CRC 2, 9.8, soil water V.4 | $-A^{2} u \log(u)^{2}/4 + A^{2} u \log(u)/4 - A u_{z} \log(u) - Bc u - C u \log(u) + u_{t} - u_{xx} - u_{zz} = 0$ | 4 | 3 | (0, 0, 0, u e<sup>-A z/2 + C t</sup>) |
| CRC 2, 9.8, soil water V.6 | $-A u u_{z} - Bc u - C + u_{t} - u_{xx} - u_{zz} = 0$ | 4 | 3 | (0, 0, e<sup>Bc t</sup>, -Bc e<sup>Bc t</sup>/A) |
| CRC 3, 8.1.7 | $a'(x) y/2 + y' a(x) + y''' = 0$ | 7 | 1 | – |
| CRC 3, 8.1.7 | $a'(x) y' + y (3 a''(x)/10 + 9 a(x)^{2}/100) + y'' a(x) + y'''' = 0$ | 8 | 1 | – |
| CRC 3, 8.1.7 | $3 a'(x) y''/2 + y (a'''(x)/5 + 4 a'(x) a(x)/25) + y' (9 a''(x)/10 + 4 a(x)^{2}/25) + y''' a(x) + y^{5} = 0$ | 9 | 1 | – |
| CRC 3, 8.1.7 | $2 a'(x) y''' + y (a''''(x)/7 + 31 a''(x) a(x)/245 + 26 a'(x)^{2}/245 + 9 a(x)^{3}/1715) + y' (4 a'''(x)/5 + 74 a'(x) a(x)/175) + y'' (9 a''(x)/5 + 37 a(x)^{2}/175) + y'''' a(x) + y^{6} = 0$ | 10 | 1 | – |
| CRC 3, 8.1.7 | $5 a'(x) y''''/2 + y (39 a'''(x) a(x)/392 + 177 a''(x) a'(x)/784 + 27 a'(x) a(x)^{2}/1372 + 3 a^{5}(x)/28) + y' (5 a''''(x)/7 + 22 a''(x) a(x)/49 + 295 a'(x)^{2}/784 + 9 a(x)^{3}/686) + y'' (2 a'''(x) + 3 a'(x) a(x)/4) + y''' (3 a''(x) + a(x)^{2}/4) + y^{5} a(x) + y^{7} = 0$ | 11 | 1 | – |
| CRC 3, 8.1.7 | $3 a'(x) y^{5} + y (5 a''''(x) a(x)/63 + 113 a'''(x) a'(x)/504 + 17 a''(x)^{2}/112 + 827 a''(x) a(x)^{2}/42336 + 347 a'(x)^{2} a(x)/10584 + a^{6}(x)/12 + 25 a(x)^{4}/112896) + y' (131 a'''(x) a(x)/294 + 99 a''(x) a'(x)/98 + 3229 a'(x) a(x)^{2}/49392 + 9 a^{5}(x)/14) + y'' (15 a''''(x)/7 + 197 a''(x) a(x)/196 + 165 a'(x)^{2}/196 + 3229 a(x)^{3}/148176) + y''' (4 a'''(x) + 47 a'(x) a(x)/42) + y'''' (9 a''(x)/2 + 47 a(x)^{2}/168) + y^{6} a(x) + y^{8} = 0$ | 12 | 1 | – |
| CRC 3, 8.1.9 | $A0 y + A1 y' + y''' = 0$ | 5 | 2 | – |
| CRC 3, 8.1.9 | $A0 y + A1 y' + A2 y'' + y'''' = 0$ | 6 | 2 | – |
| CRC 3, 8.2.2, L3;6 | $-C y'^{(a - 2)/(a - 1)} + y'' = 0$ | 3 | 2 | – |
| CRC 3, 8.2.2, L3;9 | $-C ((y'^{2} + (-x y' + y)^{2} + 1)/(x^{2} + y^{2} + 1))^{3/2} + y'' = 0$ | 3 | 0 | – |
| CRC 3, 8.2.2, L3;3 (Mahomed) | $-C e^{-y'} + x y'' + 1 = 0$ | 3 | 2 | (1, -log(x)) |
| CRC 3, 8.2.2, L3;6 (Mahomed) | $-C y'^{(2 a - 1)/(a - 1)} + x y'' - y' (a - 1) = 0$ | 3 | 2 | (x<sup>1 - a</sup>, 0) |
| CRC 3, 8.2.3 | $-a y'^{3} - b y'^{2} + x y'' - y' (1 + b^{2}/(3 a)) - b/(3 a) - b^{3}/(27 a^{2}) = 0$ | 8 | 3 | – |
| CRC 3, 8.2.3 | $x y'' + y'^{3} - 6 y'^{2} + 11 y' - 6 = 0$ | 8 | 3 | – |
| CRC 3, 8.2.4 | $-k/y^{3} + y b(x) + y'' = 0$ | 3 | 0 | – |
| CRC 3, 8.2.4 | $A'(x) y' - k e^{-2 A(x)}/y^{3} + y b(x) + y'' = 0$ | 3 | 0 | – |
| CRC 3, 8.3.3, L2;2 I | $-y''^{2} f(y', x y'') + y''' = 0$ | 2 | 1 | – |
| CRC 3, 8.3.3, L2;2 II | $-y' f(x, y''/y') + y''' = 0$ | 2 | 1 | – |
| CRC 3, 8.3.3, L3;3 I | $-y''^{2} f(y'' e^{y'}) + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;3 II | $-y'' f(e^{x}/y'') + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;4 I | $-y''^{3/2} f(y''/y'^{2}) + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;4 II | $-y''^{2} f(x y'') + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;6 I | $-y''^{(a - 3)/(a - 2)} f(y'^{a - 2} y''^{1 - a}) + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;6 II | $-y''^{(2 - 3 a)/(1 - 2 a)} f(x^{1 - 2 a} y''^{1 - a}) + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;7 I | $-y''^{2} (3 y' + f(y'' e^{-b \arctan(y')}/(y'^{2} + 1)^{3/2}))/(y'^{2} + 1) + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;7 II | $-y'' (-3 x + f(y'' (x^{2} + 1)^{3/2} e^{-b \arctan(x)}))/(x^{2} + 1) + y''' = 0$ | 3 | 2 | – |
| CRC 3, 8.3.3, L3;8 I | $y''' - 3 y''^{2}/y' - y'^{4} f((2 x y'' + y')/y'^{3})/x^{2} = 0$ | 3 | 1 | – |
| CRC 3, 8.3.3, L3;8 II | $-3 y' y''^{2}/(y'^{2} + 1) + y''' - (y'^{2} + 1)^{2} f((x y'' - y'^{3} - y')/(y'^{2} + 1)^{3/2})/x^{2} = 0$ | 3 | 1 | – |
| CRC 3, 8.3.3, L3;8 III | $-3 y' y''^{2}/(y'^{2} - 1) + y''' - (y'^{2} - 1)^{2} f((x y'' + y'^{3} - y')/(1 - y'^{2})^{3/2})/x^{2} = 0$ | 3 | 1 | – |
| CRC 3, 8.3.3, L3;8 IV | $-y' f(x) + y''' - 3 y''^{2}/(2 y') = 0$ | 6 | 3 | – |
| CRC 3, 8.3.3, L4;1 | $-h'''(x) y''/h''(x) + y''' = 0$ | 4 | 3 | (0, h(x)) |
| CRC 3, 8.3.3, L4;3 | $-C y''^{(b - 2)/(b - 1)} + y''' = 0$ | 4 | 3 | – |
| CRC 3, 8.3.3, L4;5 I | $2 w^{2} y' + y''' - 3 y''^{2}/(2 y') = 0$ | 6 | 4 | (e<sup>2 w x</sup>, 0), (e<sup>-2 w x</sup>, 0) |
| CRC 3, 9.1.1.2 | $-A/u^{3} - u w^{2} + u'' = 0$ | 3 | 1 | (e<sup>2 θ w</sup>, u w e<sup>2 θ w</sup>), (e<sup>-2 θ w</sup>, -u w e<sup>-2 θ w</sup>) |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - F(w_{xx}) = 0$ | 6 | 4 | (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>) |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - e^{w_{xx}} = 0$ | 7 | 5 | (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>) |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - w_{xx}^{σ + 1} = 0$ | 7 | 5 | (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>) |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - 1/w_{xx} = 0$ | 8 | 5 | (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>), (0, e<sup>-ε t</sup>, -ε w e<sup>-ε t</sup>) |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - 1/w_{xx}^{1/3} = 0$ | 8 | 6 | (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>) |
| CRC 3, 9.2.1.3.2 | $ε w_{t} + w_{tt} - \log(w_{xx}) = 0$ | 7 | 5 | (0, 0, e<sup>-ε t</sup>), (0, 0, x e<sup>-ε t</sup>) |
| CRC 3, 9.2.2.1.2 | $-(u_{x}/u^{2})_{x} - (u_{y}/u^{2})_{y} + ε u_{t} + u_{tt} = 0$ | 6 | 5 | (e<sup>-ε t</sup>, 0, 0, -ε u e<sup>-ε t</sup>) |
| CRC 3, 9.2.3.1.2 | $-(u_{x}/u^{2})_{x} - (u_{y}/u^{2})_{y} - (u_{z}/u^{2})_{z} + ε u_{t} + u_{tt} = 0$ | 9 | 8 | (e<sup>-ε t</sup>, 0, 0, 0, -ε u e<sup>-ε t</sup>) |
| Nucci, Sanchini (24), case A | $-a u (-a (2 a - c)/(3 a - 2 c) + c) + u' (-2 a (2 a - c)/(3 a - 2 c) + a + c) + u'' - u'^{2} (-a (2 a - c)/(3 a - 2 c) + 2 a)/(a u) + a c u^{2}/K = 0$ | 2 | 1 | (e<sup>t (a - c)</sup>, u (-2 a + 2 c) e<sup>t (a - c)</sup>) |
| Nucci, Sanchini (24), case B | $-2 c u (c - h) + u' (3 c - 2 h) + u'' - u'^{2} (4 c - h)/(2 c u) + 2 c^{2} u^{2}/K = 0$ | 2 | 1 | (e<sup>-c t</sup>, 2 c u e<sup>-c t</sup>) |
| Nucci, Sanchini (42) | $c^{2} u + u'' - 5 u'^{2}/(4 u) + 2 c^{2} u^{2}/K = 0$ | 3 | 1 | (e<sup>-c t</sup>, 2 c u e<sup>-c t</sup>), (e<sup>c t</sup>, -2 c u e<sup>c t</sup>) |
| Nucci, Sanchini (45): linearizable third order equation | $-c^{2} u' + u''' - 9 u' u''/(2 u) + 15 u'^{3}/(4 u^{2}) = 0$ | 7 | 2 | (e<sup>c t</sup>, -2 c u e<sup>c t</sup>), (e<sup>-c t</sup>, 2 c u e<sup>-c t</sup>), (0, u<sup>3/2</sup> e<sup>c t</sup>) ... |
| Abd-el-Malek, Amin (46) | $δ u/t + t^{-δ n + lam (-δ n + 1)} u_{xxx} + u^{n} u_{x} + u_{t} = 0$ | 2 | 1 | – |
| Broadbridge (6) | $-c u \log(u) + u_{t} - u_{xx} - u_{yy} - u_{zz} = 0$ | 11 | 7 | (0, 0, 0, 0, u e<sup>c t</sup>), (e<sup>c t</sup>, 0, 0, 0, -c u x e<sup>c t</sup>/2), (0, e<sup>c t</sup>, 0, 0, -c u y e<sup>c t</sup>/2) ... |
| Orhan (10) | $(c n y^{n - 1} y'/m^{2})' - c y^{n} = 0$ | 8 | 2 | (0, y<sup>1 - n</sup> cosh(m x)/(c n)), (0, y<sup>1 - n</sup> sinh(m x)/(c n)), (0, y<sup>n</sup> y<sup>1 - n</sup>/n) ... |
| Orhan (10) | $(y' (2 c y + 4 r y^{3})/m^{2})' - c y^{2} - r y^{4} = 0$ | 8 | 1 | (0, cosh(m x)/(2 c y + 4 r y<sup>3</sup>)), (0, sinh(m x)/(2 c y + 4 r y<sup>3</sup>)), (0, (c y<sup>2</sup> + r y<sup>4</sup>)/(2 c y + 4 r y<sup>3</sup>)) ... |
| Huang, Li, Yu, Table 1.7 | $-(d u_{x}/u^{4})_{x} + (u_{xxx}/u^{4})_{x} - f/u^{3} - u w/4 + u_{tt} = 0$ | 4 | 2 | (e<sup>t √w</sup>, 0, u √w e<sup>t √w</sup>/2), (e<sup>-t √w</sup>, 0, -u √w e<sup>-t √w</sup>/2) |
| Huang, Li, Yu, Table 1.10 | $-(0)_{x} + (u_{xxx}/u^{4})_{x} - f u + u_{tt} = 0$ | 5 | 3 | (e<sup>2 √f t</sup>, 0, √f u e<sup>2 √f t</sup>), (e<sup>-2 √f t</sup>, 0, -√f u e<sup>-2 √f t</sup>) |
| Cherniha, Serov, Pliukhin, Table 1.2 | $-(u_{x} e^{u})_{x} - p + u_{t} = 0$ | 4 | 3 | (e<sup>-p t</sup>, 0, p e<sup>-p t</sup>) |
| Cherniha, Serov, Pliukhin, Table 1.3 | $-(u_{x} e^{u})_{x} + u_{t} - u_{x} e^{u} - 2 e^{u}/9 = 0$ | 4 | 3 | (0, e<sup>-x/3</sup>, -2 e<sup>-x/3</sup>/3) |
| Cherniha, Serov, Pliukhin, Table 1.4 | $-(u_{x} e^{u})_{x} - p + u_{t} - u_{x} e^{u} - 2 e^{u}/9 = 0$ | 4 | 2 | (e<sup>-p t</sup>, 0, p e<sup>-p t</sup>), (0, e<sup>-x/3</sup>, -2 e<sup>-x/3</sup>/3) |
| Cherniha, Serov, Pliukhin, Table 1.5 | $-(u_{x} e^{u})_{x} - l3 u_{x} e^{u} - l6 e^{u} - p + u_{t} = 0$ | 3 | 2 | (e<sup>-p t</sup>, 0, p e<sup>-p t</sup>) |
| Bruzon, Garrido, Recio (6) | $(f2 u - h1 s^{2}/(a + u)^{1/3})_{x} + (g1 u)_{xxx} + (h1/(a + u)^{1/3})_{xyy} + u_{t} = 0$ | 6 | 4 | (0, 0, e<sup>2 s y</sup>, -3 s (a + u) e<sup>2 s y</sup>), (0, 0, e<sup>-2 s y</sup>, 3 s (a + u) e<sup>-2 s y</sup>) |
| Batsukh, Zunderiya, Theorem 2.1 b) | $-(k1 u_{x} x e^{k2 u})_{x}/x - k3 e^{k2 u} - k5 + u_{t} = 0$ | 2 | 1 | (0, e<sup>-k2 k5 t</sup>, k5 e<sup>-k2 k5 t</sup>) |
| Batsukh, Zunderiya, Theorem 2.1 c) | $-(k1 u_{x} x e^{k2 u})_{x}/x - k5 + u_{t} = 0$ | 3 | 2 | (0, e<sup>-k2 k5 t</sup>, k5 e<sup>-k2 k5 t</sup>) |
| Gungor Example 3.8, nilpotent | $-c y'^{5} + y' y''' - 3 y''^{2} = 0$ | 7 | 5 | – |
| Gungor Example 4.5, sphere | $-ν (y'^{2}/\sin(y)^{2} + 1)^{3/2} \sin(y)^{2} - 2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 3 | 1 | (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |
| Gungor Example 4.11, m = -15/7 | $-K y^{2}/x^{15/7} + y'' = 0$ | 2 | 1 | (x<sup>6/7</sup>, (147 K y (49 K x<sup>6/7</sup> y + 10 x) + 72 x<sup>8/7</sup>)/(343 K (49 K x y + 6 x<sup>8/7</sup>))) |
| Gungor Example 4.11, m = -20/7 | $-K y^{2}/x^{20/7} + y'' = 0$ | 2 | 1 | (x<sup>8/7</sup>, (9604 K<sup>2</sup> x<sup>8/7</sup> y<sup>2</sup> + 588 K x<sup>2</sup> y - 72 x<sup>20/7</sup>)/(343 K (49 K x y + 6 x<sup>13/7</sup>))) |
| Gungor Example 4.16, (133) | $-y' + y'' - e^{2 y} + 1 = 0$ | 2 | 1 | (e<sup>-x</sup>, e<sup>-x</sup>) |
| Gungor Example 4.16, k = 1 | $-a/y - y' + y'' = 0$ | 2 | 1 | (e<sup>x</sup>, y e<sup>x</sup>) |
| Gungor Example 4.16, (137) | $-y (k^{2} - 1)/4 - y^{(1 - 3 k)/(k + 1)} - y' + y'' = 0$ | 2 | 1 | (e<sup>k x</sup>, y (k + 1) e<sup>k x</sup>/2) |
| Gungor Example 5.12 | $-s y'^{2}/y + x y + y'' = 0$ | 8 | 1 | – |
| Gungor Example 5.13 | $-a y'^{3} + x y'' - y' = 0$ | 8 | 3 | (1/x, 0), (y/x, 0) |
| GeM (4.3) | $(R V)_{x} + R_{t} = 0,\quad P_{x} + R (V V_{x} + V_{t}) = 0,\quad 3 P V_{x} + P_{t} + P_{x} V = 0$ | 7 | 4 | – |
| LieNLSD: 2D cubic Schroedinger equation as a real system | $-u^{2} v + u_{t} - v^{3} + v_{xx}/2 + v_{yy}/2 = 0,\quad u^{3} + u v^{2} - u_{xx}/2 - u_{yy}/2 + v_{t} = 0$ | 9 | 8 | (-t<sup>2</sup>, -t x, -t y, t u + v (x<sup>2</sup> + y<sup>2</sup>)/2, t v - u (x<sup>2</sup> + y<sup>2</sup>)/2) |
| LieDiscover | $μ u + u u_{x} + u_{t} - u_{xx} = 0$ | 3 | 2 | (e<sup>-μ t</sup>, 0, -μ e<sup>-μ t</sup>) |
| Timoshenko beam, damped, χ nonlinear, d<sup>2</sup> = 4 k ρ2 | $-(φ_{x} + ψ)_{x} d^{2}/(4 ρ2) + φ_{tt} ρ1 = 0,\quad -χ'(ψ_{x}) + d^{2} (φ_{x} + ψ)/(4 ρ2) + d ψ_{t} + ψ_{tt} ρ2 = 0$ | 8 | 6 | (0, 0, 0, e<sup>-d t/(2 ρ2)</sup>), (0, 0, 0, t e<sup>-d t/(2 ρ2)</sup>) |
| Timoshenko beam, damped, χ nonlinear, d<sup>2</sup> - 4 k ρ2 = lam<sup>2</sup> | $-(φ_{x} + ψ)_{x} (d^{2} - lam^{2})/(4 ρ2) + φ_{tt} ρ1 = 0,\quad -χ'(ψ_{x}) + d ψ_{t} + ψ_{tt} ρ2 + (d^{2} - lam^{2}) (φ_{x} + ψ)/(4 ρ2) = 0$ | 8 | 5 | (0, 0, 0, e<sup>t (-d + lam)/(2 ρ2)</sup>), (0, 0, 0, e<sup>t (-d - lam)/(2 ρ2)</sup>) |
| Timoshenko beam, damped, χ nonlinear, d<sup>2</sup> - 4 k ρ2 = -lam<sup>2</sup> | $-(φ_{x} + ψ)_{x} (d^{2} + lam^{2})/(4 ρ2) + φ_{tt} ρ1 = 0,\quad -χ'(ψ_{x}) + d ψ_{t} + ψ_{tt} ρ2 + (d^{2} + lam^{2}) (φ_{x} + ψ)/(4 ρ2) = 0$ | 8 | 5 | (0, 0, 0, e<sup>-d t/(2 ρ2)</sup> cos(lam t/(2 ρ2))), (0, 0, 0, e<sup>-d t/(2 ρ2)</sup> sin(lam t/(2 ρ2))) |
| Gandarias, Venero, Ramirez u<sub>t</sub> = (u<sup>3</sup>)<sub>xx</sub> + 5/2/(x + lam) (u<sup>3</sup>)<sub>x</sub> | $-5 (u^{3})_{x}/(2 lam + 2 x) - (u^{3})_{xx} + u_{t} = 0$ | 4 | 3 | (1/√(lam + x), 0, -u/(2 (lam + x)<sup>3/2</sup>)) |
| Gandarias, Venero, Ramirez u<sub>t</sub> = (u<sup>n</sup>)<sub>xx</sub> + C/(x + lam) (u<sup>n</sup>)<sub>x</sub>, C = (3 n + 1)/(n + 1) | $-(u^{n})_{x} (3 n + 1)/((lam + x) (n + 1)) - (u^{n})_{xx} + u_{t} = 0$ | 4 | 3 | ((lam + x)<sup>(1 - n)/(n + 1)</sup>, 0, -2 u/((lam + x)<sup>2 n/(n + 1)</sup> (n + 1))) |
| Abuloha et al. L4;3 | $-α u''^{(b - 2)/(b - 1)} + u''' = 0$ | 4 | 3 | – |
| Ozemir, Gungor Table 1 L1 | $ep v (v^{2} + w^{2})/x - ga w (v^{2} + w^{2})/x + h1 v/x^{2} - h2 w/x^{2} + v_{xx} - w_{t} = 0,\quad ep w (v^{2} + w^{2})/x + ga v (v^{2} + w^{2})/x + h1 w/x^{2} + h2 v/x^{2} + v_{t} + w_{xx} = 0$ | 4 | 3 | (t x, t<sup>2</sup>, -t v/2 - w x<sup>2</sup>/4, -t w/2 + v x<sup>2</sup>/4) |
| Ozemir, Gungor Table 1 L5 | $ep v (v^{2} + w^{2})/(t^{2} + 1) - ga w (v^{2} + w^{2})/(t^{2} + 1) + h1 v/(t^{2} + 1) + v_{xx} - w (2 h2 - t)/(2 t^{2} + 2) - w_{t} = 0,\quad ep w (v^{2} + w^{2})/(t^{2} + 1) + ga v (v^{2} + w^{2})/(t^{2} + 1) + h1 w/(t^{2} + 1) + v (2 h2 - t)/(2 t^{2} + 2) + v_{t} + w_{xx} = 0$ | 4 | 3 | (t x, t<sup>2</sup> + 1, -w x<sup>2</sup>/4, v x<sup>2</sup>/4) |
| Ozemir, Gungor (3.30) | $g1 v (v^{2} + w^{2})/x - g2 w (v^{2} + w^{2})/x + h1 v/x^{2} - h2 w/x^{2} + q1 v (v^{2} + w^{2})^{2} - q2 w (v^{2} + w^{2})^{2} + v_{xx} - w_{t} = 0,\quad g1 w (v^{2} + w^{2})/x + g2 v (v^{2} + w^{2})/x + h1 w/x^{2} + h2 v/x^{2} + q1 w (v^{2} + w^{2})^{2} + q2 v (v^{2} + w^{2})^{2} + v_{t} + w_{xx} = 0$ | 4 | 3 | (t x, t<sup>2</sup>, -t v/2 - w x<sup>2</sup>/4, -t w/2 + v x<sup>2</sup>/4) |
| Popovych, Kunzinger, Eshraghi 1.2 | $u (u^{2} + v^{2} + x^{2} vv(t) + (u^{2} + v^{2})^{2}) + u_{xx} - v w(t) - v_{t} = 0,\quad u w(t) + u_{t} + v (u^{2} + v^{2} + x^{2} vv(t) + (u^{2} + v^{2})^{2}) + v_{xx} = 0$ | 3 | 1 | – |
| Popovych, Kunzinger, Eshraghi 1.4 | $-ν v + u (u^{2} + v^{2} + x^{2} + (u^{2} + v^{2})^{2}) + u_{xx} - v_{t} = 0,\quad ν u + u_{t} + v (u^{2} + v^{2} + x^{2} + (u^{2} + v^{2})^{2}) + v_{xx} = 0$ | 4 | 2 | – |
| Popovych, Kunzinger, Eshraghi 1.5 | $-ν v + u (u^{2} + v^{2} - x^{2} + (u^{2} + v^{2})^{2}) + u_{xx} - v_{t} = 0,\quad ν u + u_{t} + v (u^{2} + v^{2} - x^{2} + (u^{2} + v^{2})^{2}) + v_{xx} = 0$ | 4 | 2 | – |
| Popovych, Kunzinger, Eshraghi 2.1 | $u (s1 \log(u^{2} + v^{2})/2 + Vr(x)) + u_{xx} - v (s2 \log(u^{2} + v^{2})/2 + Vi(x)) - v_{t} = 0,\quad u (s2 \log(u^{2} + v^{2})/2 + Vi(x)) + u_{t} + v (s1 \log(u^{2} + v^{2})/2 + Vr(x)) + v_{xx} = 0$ | 3 | 2 | – |
| Popovych, Kunzinger, Eshraghi 2.2 | $u (s1 \log(u^{2} + v^{2})/2 + x^{2} vv(t)) + u_{xx} - v (s2 \log(u^{2} + v^{2})/2 + x w(t)) - v_{t} = 0,\quad u (s2 \log(u^{2} + v^{2})/2 + x w(t)) + u_{t} + v (s1 \log(u^{2} + v^{2})/2 + x^{2} vv(t)) + v_{xx} = 0$ | 4 | 1 | – |
| Popovych, Kunzinger, Eshraghi 2.3 | $s1 u \log(u^{2} + v^{2})/2 + u_{xx} - v (ν x + s2 \log(u^{2} + v^{2})/2) - v_{t} = 0,\quad s1 v \log(u^{2} + v^{2})/2 + u (ν x + s2 \log(u^{2} + v^{2})/2) + u_{t} + v_{xx} = 0$ | 5 | 3 | – |
| Popovych, Kunzinger, Eshraghi 2.4 | $u (μ^{2} x^{2} + s1 \log(u^{2} + v^{2})/2) + u_{xx} - v (ν x + s2 \log(u^{2} + v^{2})/2) - v_{t} = 0,\quad u (ν x + s2 \log(u^{2} + v^{2})/2) + u_{t} + v (μ^{2} x^{2} + s1 \log(u^{2} + v^{2})/2) + v_{xx} = 0$ | 5 | 2 | – |
| Popovych, Kunzinger, Eshraghi 2.5 | $u (-μ^{2} x^{2} + s1 \log(u^{2} + v^{2})/2) + u_{xx} - v (ν x + s2 \log(u^{2} + v^{2})/2) - v_{t} = 0,\quad u (ν x + s2 \log(u^{2} + v^{2})/2) + u_{t} + v (-μ^{2} x^{2} + s1 \log(u^{2} + v^{2})/2) + v_{xx} = 0$ | 5 | 2 | – |
| Popovych, Ivanova, Eshraghi 2.4 | $-ν v + u x + u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} = 0,\quad ν u + u_{t} + v x + v (u^{2} + v^{2})^{gam/2} + v_{xx} = 0$ | 4 | 3 | – |
| Popovych, Ivanova, Eshraghi 2.5 | $-ν v - u x^{2} + u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} = 0,\quad ν u + u_{t} - v x^{2} + v (u^{2} + v^{2})^{gam/2} + v_{xx} = 0$ | 4 | 2 | – |
| Popovych, Ivanova, Eshraghi 2.6 | $-ν v + u x^{2} + u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} = 0,\quad ν u + u_{t} + v x^{2} + v (u^{2} + v^{2})^{gam/2} + v_{xx} = 0$ | 4 | 2 | – |
| Popovych, Ivanova, Eshraghi 2.8 | $u x + u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} = 0,\quad u_{t} + v x + v (u^{2} + v^{2})^{gam/2} + v_{xx} = 0$ | 5 | 3 | – |
| Popovych, Ivanova, Eshraghi 2.9 | $u x^{2} + u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} - v (4 - gam)/gam = 0,\quad u_{t} + v x^{2} + v (u^{2} + v^{2})^{gam/2} + v_{xx} + u (4 - gam)/gam = 0$ | 5 | 2 | – |
| Popovych, Ivanova, Eshraghi 3.1 | $al u/x^{2} - be v/x^{2} + u (u^{2} + v^{2})^{2} + u_{xx} - v_{t} = 0,\quad al v/x^{2} + be u/x^{2} + u_{t} + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 4 | 3 | – |
| Popovych, Ivanova, Eshraghi 3.2 | $-be v/x^{2} + u (u^{2} + v^{2})^{2} + u (al/x^{2} + x^{2}) + u_{xx} - v_{t} = 0,\quad be u/x^{2} + u_{t} + v (u^{2} + v^{2})^{2} + v (al/x^{2} + x^{2}) + v_{xx} = 0$ | 4 | 2 | – |
| Popovych, Ivanova, Eshraghi 3.3 | $-be v/x^{2} + u (u^{2} + v^{2})^{2} + u (al/x^{2} - x^{2}) + u_{xx} - v_{t} = 0,\quad be u/x^{2} + u_{t} + v (u^{2} + v^{2})^{2} + v (al/x^{2} - x^{2}) + v_{xx} = 0$ | 4 | 2 | – |
| Popovych, Ivanova, Eshraghi 3.8 | $u (u^{2} + v^{2})^{2} + u_{xx} - v_{t} = 0,\quad u_{t} + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 6 | 5 | – |
| Popovych, Ivanova, Eshraghi 3.9 | $u x + u (u^{2} + v^{2})^{2} + u_{xx} - v_{t} = 0,\quad u_{t} + v x + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 6 | 3 | – |
| Popovych, Ivanova, Eshraghi 3.10 | $u x^{2} + u (u^{2} + v^{2})^{2} + u_{xx} - v_{t} = 0,\quad u_{t} + v x^{2} + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 6 | 2 | – |
| Popovych, Ivanova, Eshraghi 3.11 | $-u x^{2} + u (u^{2} + v^{2})^{2} + u_{xx} - v_{t} = 0,\quad u_{t} - v x^{2} + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 6 | 2 | – |
| Boyko, Popovych, Shapoval | $-x + x'' = 0,\quad -2 y + y'' = 0$ | 7 | 3 | – |
| Boyko, Popovych, Shapoval | $-x + x'' - y = 0,\quad -y + y'' = 0$ | 7 | 3 | – |
| Boyko, Popovych, Shapoval | $x'' - y = 0,\quad y'' = 0$ | 8 | 7 | – |
| Boyko, Popovych, Shapoval | $-x + x'' = 0,\quad y'' = 0$ | 7 | 5 | – |
| Boyko, Popovych, Shapoval | $-x + x'' = 0,\quad -2 y + y'' = 0,\quad -3 z + z'' = 0$ | 10 | 4 | – |
| Boyko, Popovych, Shapoval | $-x + x'' - y = 0,\quad -y + y'' - z = 0,\quad -z + z'' = 0$ | 10 | 4 | – |
| Boyko, Popovych, Shapoval | $x'' - y = 0,\quad y'' - z = 0,\quad z'' = 0$ | 11 | 8 | – |
| Boyko, Popovych, Shapoval | $-x + x'' - y = 0,\quad -y + y'' = 0,\quad -z + z'' = 0$ | 12 | 6 | – |
| Boyko, Popovych, Shapoval | $x'' - y = 0,\quad y'' = 0,\quad z'' = 0$ | 13 | 12 | – |
| Boyko, Popovych, Shapoval | $-x + x'' = 0,\quad -y + y'' = 0,\quad -2 z + z'' = 0$ | 12 | 6 | – |
| Boyko, Popovych, Shapoval | $-x + x'' - y = 0,\quad -y + y'' = 0,\quad -2 z + z'' = 0$ | 10 | 4 | – |
| Boyko, Popovych, Shapoval | $x'' - y = 0,\quad y'' = 0,\quad -z + z'' = 0$ | 10 | 7 | – |
| Meleshko, Moyo, Oguis | $-b11 y - b12 z + y'' = 0,\quad -b21 y - b22 z - 4 lam z' + z'' = 0$ | 6 | 2 | – |
| Meleshko, Moyo, Oguis | $-b12 z - y (b22 + 4 lam^{2}) + y'' = 0,\quad -b22 z - 4 lam z' + z'' = 0$ | 7 | 2 | (0, z e<sup>-2 lam t</sup>, 0) |
| Meleshko, Moyo, Oguis (16) | $-b12 z - lam^{2} y/4 + y'' = 0,\quad 15 lam^{2} z/4 - 4 lam z' + z'' = 0$ | 8 | 2 | (0, z e<sup>-2 lam t</sup>, 0), (2 e<sup>-lam t</sup>, -lam y e<sup>-lam t</sup>, 3 lam z e<sup>-lam t</sup>) |
| Huang, Ivanova Table 2.2b | $-(u_{x} H(u))_{x} + u_{tt} e^{-2 x - e^{-x}} - u_{x} H(u) = 0$ | 2 | 1 | (2 e<sup>x</sup>, t, 0) |
| Huang, Ivanova Table 2.2c | $-(u_{x} H(u))_{x} + u_{tt} (1 + e^{-x})^{lam} e^{-2 x} - u_{x} H(u) = 0$ | 2 | 1 | (-2 e<sup>x</sup> - 2, t (lam + 2), 0) |
| Huang, Ivanova Table 2.3b | $-(u_{x} H(u))_{x} + u_{tt} e^{-2 x} - u_{x} H(u) = 0$ | 3 | 2 | (e<sup>x</sup>, 0, 0) |
| Huang, Ivanova Table 3.7b | $-(u_{x} e^{u})_{x} + u_{tt} e^{-2 x} - u_{x} e^{u} = 0$ | 4 | 3 | (e<sup>x</sup>, 0, 0) |
| Huang, Ivanova Table 3.7d | $-(u_{x} e^{u})_{x} + u_{tt} e^{-2 x}/(1 + e^{-x})^{3} - u_{x} e^{u} = 0$ | 4 | 2 | (2 e<sup>x</sup> + 2, t, 0), ((1 + e<sup>-x</sup>)<sup>2</sup> e<sup>x</sup>, 0, -1 - e<sup>-x</sup>) |
| Huang, Ivanova Table 4.7b | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{tt} e^{-2 x} = 0$ | 4 | 3 | (e<sup>x</sup>, 0, 0) |
| Huang, Ivanova Table 4.7d | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{tt} (1 + e^{-x})^{(-3 μ - 4)/(μ + 1)} e^{-2 x} = 0$ | 4 | 2 | ((1 + e<sup>-x</sup>) (2 μ + 2) e<sup>x</sup>, t (μ + 2), 0), ((1 + e<sup>-x</sup>)<sup>2</sup> (μ + 1) e<sup>x</sup>, 0, u (-1 - e<sup>-x</sup>)) |
| Huang, Ivanova Table 4.7f | $-(u_{x}/u)_{x} + u_{tt} e^{-2 x + e^{-x}} - u_{x}/u = 0$ | 4 | 2 | (e<sup>x</sup>, 0, u), (-1, t, -u e<sup>-x</sup>) |
| Huang, Ivanova Table 4.10b | $-(u_{x}/u^{4})_{x} + u_{tt} e^{-2 x} - u_{x}/u^{4} = 0$ | 5 | 4 | (e<sup>x</sup>, 0, 0) |
| Huang, Ivanova Table 4.10d | $-(u_{x}/u^{4})_{x} + u_{tt} e^{-2 x}/(1 + e^{-x})^{8/3} - u_{x}/u^{4} = 0$ | 5 | 3 | ((3 + 3 e<sup>-x</sup>) e<sup>x</sup>, t, 0), (3 (1 + e<sup>-x</sup>)<sup>2</sup> e<sup>x</sup>, 0, u (1 + e<sup>-x</sup>)) |
| Huang, Ivanova Table 4.11b | $-(u_{x}/u^{4/3})_{x} + u_{tt} e^{-2 x} - u_{x}/u^{4/3} = 0$ | 5 | 3 | (e<sup>-x</sup>, 0, 3 u e<sup>-x</sup>), (e<sup>x</sup>, 0, 0) |
| Ndogmo (3.12a), p = -15 | $-y^{2} + y'' + 15 y'/x = 0$ | 2 | 1 | – |
| Ndogmo (3.12a), p = -10/3 | $-y^{2} + y'' + 10 y'/(3 x) = 0$ | 2 | 1 | – |
| Ndogmo (3.12a), p = -5/3 | $-y^{2} + y'' + 5 y'/(3 x) = 0$ | 2 | 1 | – |
| Ndogmo (3.14a) ii, A = -1/x | $-μ e^{y} + y'' + y'/x = 0$ | 2 | 1 | – |
| Ndogmo (3.14a) ii, θ = 2, A = tan(x) | $-μ e^{y} - y' \tan(x) + y'' - 2 = 0$ | 2 | 0 | – |
| Ndogmo (v), A = -(n + 3)/((n + 1) x) | $-y^{n} + y'' - y' (-n - 3)/(x (n + 1)) = 0$ | 2 | 1 | – |
| Ndogmo (v), A = M, n = -1 | $-M y' + y'' - 1/y = 0$ | 2 | 1 | – |
| Anco, Leal da Silva, Freire (143) | $4 c u^{2} u_{x} - c u^{2} u_{xxx} - 3 c u u_{x} u_{xx} + u_{t} - u_{txx} = 0$ | 5 | 3 | (e<sup>2 x</sup>, 0, u e<sup>2 x</sup>), (-e<sup>-2 x</sup>, 0, u e<sup>-2 x</sup>) |
| Cherniha, Broadbridge, Myroniuk 4 | $-(d u_{x})_{x} - lam u \log(u) + u_{t} + u_{xxxx} = 0$ | 3 | 2 | (0, 0, u e<sup>lam t</sup>) |
| Al-Dweik, Mustafa, Mahomed (3.42) | $-y'' (6 y'/y + 3/x) + y''' + 6 y'^{3}/y^{2} + 6 y'^{2}/(x y) + 6 y'/x^{2} + 6 y/x^{3} = 0$ | 7 | 3 | – |
| Levi, Sekera, Winternitz | $y'' - y'^{2}/y + y'/x = 0$ | 8 | 2 | (0, y log(y)), (x log(x), 0), (0, y log(x)) ... |
| Levi, Sekera, Winternitz | $-al y^{2}/x + y'' - y'^{2}/y + y'/x = 0$ | 2 | 1 | (x log(x), y (-log(x) - 2)) |
| Levi, Sekera, Winternitz | $-be/x + y'' - y'^{2}/y + y'/x = 0$ | 2 | 1 | (x log(x), y (log(x) + 2)) |
| Levi, Sekera, Winternitz | $-ga y^{3} + y'' - y'^{2}/y + y'/x = 0$ | 2 | 1 | (x log(x), y (-log(x) - 1)) |
| Levi, Sekera, Winternitz | $-de/y + y'' - y'^{2}/y + y'/x = 0$ | 2 | 1 | (x log(x), y (log(x) + 1)) |
| Levi, Sekera, Winternitz | $-y'^{2} (1/(y - 1) + 1/(2 y)) + y'' + y'/x = 0$ | 8 | 1 | (0, √y (y - 1)), (0, √y (y - 1) atanh(√y)), (x log(x), 0) ... |
| Levi, Sekera, Winternitz | $-y'^{2} (1/(y - 1) + 1/(-x + y) + 1/y)/2 + y' (1/(x - 1) + 1/(-x + y) + 1/x) + y'' - y (y - 1)/(2 x (-x + y) (x - 1)) = 0$ | 8 | 0 | – |
| Huang, Ivanova Table 1.8b | $-(u_{x}/u^{2})_{x} + u_{tt} - u_{x}/u^{2} = 0$ | 4 | 3 | (e<sup>-x</sup>, 0, u e<sup>-x</sup>) |
| Stephani (4.20) | $-y'^{3} (x - y) + y'' = 0$ | 8 | 2 | – |
| Stephani (7.70) | $y - 2 y' + y'' - (-y + y')/x = 0$ | 8 | 2 | (0, e<sup>x</sup>), (1/(2 x), y/(2 x)) |
| Stephani Exercise 7.6.5 | $-x^{2} - y + y'' = 0$ | 8 | 2 | (0, e<sup>x</sup>), (0, e<sup>-x</sup>) |
| Stephani (8.11) | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | 1 | (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |
| Stephani Exercise 8.4.2 | $3 y y'' - 5 y'^{2} = 0$ | 8 | 4 | – |
| Stephani Exercise 8.4.4 | $y'' - (2 x y' - 2 y)/x^{2} = 0$ | 8 | 5 | (y, x + 2 y<sup>2</sup>/x), (-y/x, x<sup>2</sup> - y<sup>2</sup>/x<sup>2</sup>), (x<sup>2</sup> + 1, 2 x y + y/x) |
| Stephani Exercise 9.6.4 | $4 y^{2} y''' - 18 y y' y'' + 15 y'^{3} = 0$ | 7 | 4 | – |
| EqWorld first-order PDEs 3.1.1 | $a w_{y}^{2} - b y + w_{x} = 0$ | 10 | 6 | (2 x/(3 b), a x<sup>2</sup> + y/(3 b), x (a b x<sup>2</sup>/3 + y)), (4 a x<sup>2</sup>, 4 a x (a b x<sup>2</sup> + y), a<sup>2</sup> b<sup>2</sup> x<sup>4</sup> + 6 a b x<sup>2</sup> y + y<sup>2</sup>), (-5 x<sup>2</sup>/2 + y/(2 a b), -8 a b x<sup>3</sup>/3 - 2 x y + w/b, x (-2 a b<sup>2</sup> x<sup>3</sup> - 12 b x y + 3 w)/3) ... |
| EqWorld first-order PDEs 3.1.2 | $a w_{y}^{2} + b y^{2} + w_{x} = 0$ | 10 | 3 | (y<sup>2</sup>/(4 a), w y, w<sup>2</sup> - b y<sup>4</sup>/(4 a)), (0, √(-a b) e<sup>-2 x √(-a b)</sup>/b, y e<sup>-2 x √(-a b)</sup>), (0, -√(-a b) e<sup>2 x √(-a b)</sup>/b, y e<sup>2 x √(-a b)</sup>) ... |
| Starrett | $y'' - y' (-x y' + y)/(x y) = 0$ | 8 | 2 | – |
| Steeb | $u^{2} + u_{x} + u_{xy} = 0$ | 4 | 3 | (0, e<sup>y</sup>, -u e<sup>y</sup>) |
| Polyanin-Zaitsev 2.3.1.21 | $-A y^{2}/x^{20/7} + y'' = 0$ | 2 | 1 | (x<sup>8/7</sup>, 4 x<sup>1/7</sup> y/7 - 12 x/(343 A)) |
| Polyanin-Zaitsev 2.3.1.20 | $-A y^{2}/x^{15/7} + y'' = 0$ | 2 | 1 | (x<sup>6/7</sup>, 3 y/(7 x<sup>1/7</sup>) + 12/(343 A)) |
| Polyanin-Zaitsev 2.5.2.85 | $-A x^{2} y'^{3}/y^{20/7} + y'' = 0$ | 2 | 1 | (4 x y<sup>1/7</sup>/7 + 12 y/(343 A), y<sup>8/7</sup>) |
| Polyanin-Zaitsev 2.5.2.82 | $-A x^{2} y'^{3}/y^{15/7} + y'' = 0$ | 2 | 1 | (3 x/(7 y<sup>1/7</sup>) - 12/(343 A), y<sup>6/7</sup>) |
| Polyanin-Zaitsev 2.5.2.28 | $-A x y'^{3}/y^{2} + y'' = 0$ | 8 | 2 | – |
| Polyanin-Zaitsev 2.5.2.21 | $-A y y'^{3} + y'' = 0$ | 8 | 4 | – |
| Polyanin-Zaitsev 2.6.1.1 | $-A x^{n + 1} y^{m} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.2 | $-A x^{n + 1} y^{m} + x y'' - y' (-m - n - 3)/(m + 1) = 0$ | 2 | 1 | (x<sup>(m - n - 1)/(m + 1)</sup>, x<sup>(-n - 2)/(m + 1)</sup> y (-n - 2)/(m + 1)) |
| Polyanin-Zaitsev 2.6.1.6 | $-A y^{m}/x + x y'' + y' = 0$ | 2 | 1 | (x log(x), -2 y/(m - 1)) |
| Polyanin-Zaitsev 2.6.1.40 | $-A x^{n + 1}/y^{4} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.42 | $-A x^{n + 1}/y^{4} + x y'' - y' (n/3 - 1/3) = 0$ | 2 | 1 | (x<sup>n/3 + 5/3</sup>, x<sup>n/3 + 2/3</sup> y (n/3 + 2/3)) |
| Polyanin-Zaitsev 2.6.1.41 | $-A/(x y^{4}) + x y'' + y' = 0$ | 2 | 1 | (x log(x), 2 y/5) |
| Polyanin-Zaitsev 2.6.1.35 | $-A x^{n + 1}/y^{5/2} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.37 | $-A x^{n + 1}/y^{5/2} + x y'' - y' (2 n/3 + 1/3) = 0$ | 2 | 1 | (x<sup>2 n/3 + 7/3</sup>, x<sup>2 n/3 + 4/3</sup> y (2 n/3 + 4/3)) |
| Polyanin-Zaitsev 2.6.1.36 | $-A/(x y^{5/2}) + x y'' + y' = 0$ | 2 | 1 | (x log(x), 4 y/7) |
| Polyanin-Zaitsev 2.6.1.8 | $-A x^{n + 1}/y^{5/3} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.9 | $-A x^{n + 1}/y^{5/3} + x y'' - y' (3 n/2 + 2) = 0$ | 2 | 1 | (x<sup>3 n/2 + 4</sup>, x<sup>3 n/2 + 3</sup> y (3 n/2 + 3)) |
| Polyanin-Zaitsev 2.6.1.22 | $-A/(x y^{5/3}) + x y'' + y' = 0$ | 2 | 1 | (x log(x), 3 y/4) |
| Polyanin-Zaitsev 2.6.1.4 | $-A x^{n + 1}/y - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.7 | $-A/(x y) - k y' + x y'' = 0$ | 2 | 1 | (x<sup>k + 2</sup>, x<sup>k + 1</sup> y (k + 1)) |
| Polyanin-Zaitsev 2.6.1.20 | $-A/(x y) + x y'' + y' = 0$ | 2 | 1 | (x log(x), y) |
| Polyanin-Zaitsev 2.6.1.12 | $-A x^{n + 1}/\sqrt{y} + x y'' - y' (-2 n - 5) = 0$ | 2 | 1 | (x<sup>-2 n - 3</sup>, x<sup>-2 n - 4</sup> y (-2 n - 4)) |
| Polyanin-Zaitsev 2.6.1.11 | $-A x^{n + 1}/\sqrt{y} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.21 | $-A/(x \sqrt{y}) + x y'' + y' = 0$ | 2 | 1 | (x log(x), 4 y/3) |
| Polyanin-Zaitsev 2.6.1.15 | $-A x^{n + 1} \sqrt{y} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.10 | $-A x^{n + 1} \sqrt{y} + x y'' - y' (-2 n/3 - 7/3) = 0$ | 2 | 1 | (x<sup>-2 n/3 - 1/3</sup>, x<sup>-2 n/3 - 4/3</sup> y (-2 n/3 - 4/3)) |
| Polyanin-Zaitsev 2.6.1.23 | $-A \sqrt{y}/x + x y'' + y' = 0$ | 2 | 1 | (x log(x), 4 y) |
| Polyanin-Zaitsev 2.6.1.33 | $-A x^{n + 1} y^{2} + x y'' - y' (-7 n - 15) = 0$ | 2 | 1 | (x<sup>n + 3</sup>, x<sup>n + 2</sup> y (-3 n - 6) - 12 (n + 2)<sup>3</sup>/A) |
| Polyanin-Zaitsev 2.6.1.30 | $-A x^{n + 1} y^{2} - n y'/2 + x y'' = 0$ | 2 | 1 | (x<sup>-n/2</sup>, 0) |
| Polyanin-Zaitsev 2.6.1.32 | $-A x^{n + 1} y^{2} + x y'' - y' (-n/3 - 5/3) = 0$ | 2 | 1 | (x<sup>1/3 - n/3</sup>, x<sup>-n/3 - 2/3</sup> y (-n/3 - 2/3)) |
| Polyanin-Zaitsev 2.6.1.34 | $-A x^{n + 1} y^{2} + x y'' - y' (-7 n/6 - 10/3) = 0$ | 2 | 1 | (x<sup>2/3 - n/6</sup>, x<sup>-n/6 - 1/3</sup> y (-2 n - 4)/3 + x<sup>-7 n/6 - 7/3</sup> (n + 2)<sup>3</sup>/(18 A)) |
| Polyanin-Zaitsev 2.6.1.31 | $-A y^{2}/x + x y'' + y' = 0$ | 2 | 1 | (x log(x), -2 y) |
| Polyanin-Zaitsev 2.4.2.31 | $-B/(x^{2} y^{4}) + y'' - 6 y/x^{2} = 0$ | 2 | 1 | (-1/(2 x<sup>4</sup>), y/x<sup>5</sup>) |
| Polyanin-Zaitsev 2.4.2.32 | $-B x^{3}/y^{4} + y'' - 6 y/x^{2} = 0$ | 2 | 1 | (x<sup>6</sup>/3, x<sup>5</sup> y) |
| Polyanin-Zaitsev 2.4.2.84 | $-A y/x^{5} - B/y^{3} + y'' = 0$ | 3 | 0 | – |
| Polyanin-Zaitsev 2.4.2.82 | $-A x y - B/y^{3} + y'' = 0$ | 3 | 0 | – |
| Polyanin-Zaitsev 2.4.2.64 | $-B/(x^{2} y^{5/2}) + y'' - 12 y/x^{2} = 0$ | 2 | 1 | (x<sup>8</sup>/4, x<sup>7</sup> y) |
| Polyanin-Zaitsev 2.4.2.65 | $-B x^{3/2}/y^{5/2} + y'' - 12 y/x^{2} = 0$ | 2 | 1 | (-1/(3 x<sup>6</sup>), y/x<sup>7</sup>) |
| Polyanin-Zaitsev 2.4.2.6 | $-B/(x^{2} y^{2}) + y'' - 2 y/x^{2} = 0$ | 2 | 1 | (x<sup>4</sup>/2, x<sup>3</sup> y) |
| Polyanin-Zaitsev 2.4.2.7 | $-B x/y^{2} + y'' - 2 y/x^{2} = 0$ | 2 | 1 | (-1/x<sup>2</sup>, y/x<sup>3</sup>) |
| Polyanin-Zaitsev 2.4.2.12 | $-B/(x^{2} y^{5/3}) + y'' - 3 y/(4 x^{2}) = 0$ | 2 | 1 | (2 x<sup>3</sup>/3, x<sup>2</sup> y) |
| Polyanin-Zaitsev 2.4.2.13 | $-B x^{2/3}/y^{5/3} + y'' - 3 y/(4 x^{2}) = 0$ | 2 | 1 | (-2/x, y/x<sup>2</sup>) |
| Polyanin-Zaitsev 2.4.2.8 | $-B/(x^{2} \sqrt{y}) + y'' + 4 y/(25 x^{2}) = 0$ | 2 | 1 | (5 x<sup>8/5</sup>/4, x<sup>3/5</sup> y) |
| Polyanin-Zaitsev 2.4.2.9 | $-B/(\sqrt{x} \sqrt{y}) + y'' + 4 y/(25 x^{2}) = 0$ | 2 | 1 | (5 x<sup>2/5</sup>, y/x<sup>3/5</sup>) |
| Polyanin-Zaitsev 2.4.2.77 | $-A y/x^{5} - B/x^{3} + y'' = 0$ | 8 | 0 | – |
| Polyanin-Zaitsev 2.4.2.76 | $-A x y - B + y'' = 0$ | 8 | 0 | – |
| Polyanin-Zaitsev 2.4.2.37 | $-B \sqrt{y}/x^{2} + y'' + 12 y/(49 x^{2}) = 0$ | 2 | 1 | (7 x<sup>8/7</sup>/4, x<sup>1/7</sup> y) |
| Polyanin-Zaitsev 2.4.2.38 | $-B \sqrt{y}/x^{3/2} + y'' + 12 y/(49 x^{2}) = 0$ | 2 | 1 | (7 x<sup>6/7</sup>/3, y/x<sup>1/7</sup>) |
| Polyanin-Zaitsev 2.4.2.71 | $-A y^{2}/x^{20/7} - B/x^{12/7} + y'' = 0$ | 1 | 0 | (343 A (49 A x<sup>8/7</sup> y - 3 x<sup>2</sup>)/(196 A y - 12 x<sup>6/7</sup>), 49 A x<sup>1/7</sup> y - 3 x) |
| Polyanin-Zaitsev 2.4.2.70 | $-A y^{2}/x^{15/7} - B/x^{9/7} + y'' = 0$ | 1 | 0 | (343 A (49 A x<sup>6/7</sup> y + 4 x)/(147 A y + 12 x<sup>1/7</sup>), 49 A y/x<sup>1/7</sup> + 4) |
| Polyanin-Zaitsev 2.4.2.61 | $-A y^{2}/x^{3} + y'' + 6 y/(25 x^{2}) = 0$ | 2 | 1 | (5 x<sup>6/5</sup>/3, x<sup>1/5</sup> y) |
| Polyanin-Zaitsev 2.4.2.63 | $-A y^{2}/x^{3} + y'' - 6 y/(25 x^{2}) = 0$ | 2 | 1 | (x<sup>6/5</sup>, 3 x<sup>1/5</sup> (25 A y - 4 x)/(125 A)) |
| Polyanin-Zaitsev 2.4.2.60 | $-A y^{2}/x^{2} + y'' + 6 y/(25 x^{2}) = 0$ | 2 | 1 | (5 x<sup>4/5</sup>/2, y/x<sup>1/5</sup>) |
| Polyanin-Zaitsev 2.4.2.62 | $-A y^{2}/x^{2} + y'' - 6 y/(25 x^{2}) = 0$ | 2 | 1 | (125 A x<sup>4/5</sup>/2, (25 A y + 6)/x<sup>1/5</sup>) |
| Polyanin-Zaitsev 2.6.2.44 | $y'^{3} (-A/y^{3} - B x/y^{5}) + y'' = 0$ | 8 | 0 | – |
| Polyanin-Zaitsev 2.6.2.145 | $y'^{3} (-B x^{2}/y^{3} + 6 x/(25 y^{2})) + y'' = 0$ | 2 | 1 | (3 y<sup>1/5</sup> (25 B x + 4 y)/(125 B), y<sup>6/5</sup>) |
| Polyanin-Zaitsev 2.6.2.144 | $y'^{3} (-B x^{2}/y^{3} - 6 x/(25 y^{2})) + y'' = 0$ | 2 | 1 | (3 x y<sup>1/5</sup>/5, y<sup>6/5</sup>) |
| Polyanin-Zaitsev 2.6.2.118 | $y'^{3} (-B/(x^{4} y^{2}) + 6 x/y^{2}) + y'' = 0$ | 2 | 1 | (x/y<sup>5</sup>, -1/(2 y<sup>4</sup>)) |
| Polyanin-Zaitsev 2.6.2.119 | $y'^{3} (-B/(x^{5/2} y^{2}) + 12 x/y^{2}) + y'' = 0$ | 2 | 1 | (x y<sup>7</sup>, y<sup>8</sup>/4) |
| Polyanin-Zaitsev 2.6.2.120 | $y'^{3} (-B/(x^{2} y^{2}) + 2 x/y^{2}) + y'' = 0$ | 2 | 1 | (x y<sup>3</sup>, y<sup>4</sup>/2) |
| Polyanin-Zaitsev 2.6.2.123 | $y'^{3} (-B/(x^{5/3} y^{2}) + 3 x/(4 y^{2})) + y'' = 0$ | 2 | 1 | (x y<sup>2</sup>, 2 y<sup>3</sup>/3) |
| Polyanin-Zaitsev 2.6.2.127 | $y'^{3} (-B/(\sqrt{x} y^{2}) - 4 x/(25 y^{2})) + y'' = 0$ | 2 | 1 | (x y<sup>3/5</sup>, 5 y<sup>8/5</sup>/4) |
| Polyanin-Zaitsev 2.6.2.129 | $y'^{3} (-B \sqrt{x}/y^{2} - 12 x/(49 y^{2})) + y'' = 0$ | 2 | 1 | (x y<sup>1/7</sup>, 7 y<sup>8/7</sup>/4) |
| Polyanin-Zaitsev 2.6.2.131 | $y'^{3} (-A x^{2}/y^{2} + 6 x/(25 y^{2})) + y'' = 0$ | 2 | 1 | ((25 A x - 6)/y<sup>1/5</sup>, 125 A y<sup>4/5</sup>/2) |
| Polyanin-Zaitsev 2.6.2.130 | $y'^{3} (-A x^{2}/y^{2} - 6 x/(25 y^{2})) + y'' = 0$ | 2 | 1 | (x/y<sup>1/5</sup>, 5 y<sup>4/5</sup>/2) |
| Polyanin-Zaitsev 2.6.2.60 | $y'^{3} (-A/y^{12/7} - B x^{2}/y^{20/7}) + y'' = 0$ | 1 | 0 | ((196 B x y<sup>1/7</sup> + 12 y)/(343 B), y<sup>8/7</sup>) |
| Polyanin-Zaitsev 2.6.2.143 | $y'^{3} (-A \sqrt{x}/y^{3/2} - 12 x/(49 y^{2})) + y'' = 0$ | 2 | 1 | (3 x/(7 y<sup>1/7</sup>), y<sup>6/7</sup>) |
| Polyanin-Zaitsev 2.6.2.59 | $y'^{3} (-A/y^{9/7} - B x^{2}/y^{15/7}) + y'' = 0$ | 1 | 0 | (3 x/(7 y<sup>1/7</sup>) - 12/(343 B), y<sup>6/7</sup>) |
| Polyanin-Zaitsev 2.6.2.134 | $y'^{3} (-A/(\sqrt{x} \sqrt{y}) - 4 x/(25 y^{2})) + y'' = 0$ | 2 | 1 | (x/(5 y<sup>3/5</sup>), y<sup>2/5</sup>) |
| Polyanin-Zaitsev 2.6.2.52 | $y'^{3} (-A/x^{3} - B x/y^{5}) + y'' = 0$ | 3 | 0 | – |
| Polyanin-Zaitsev 2.6.2.136 | $y'^{3} (-A y^{2/3}/x^{5/3} + 3 x/(4 y^{2})) + y'' = 0$ | 2 | 1 | (-x/(2 y<sup>2</sup>), 1/y) |
| Polyanin-Zaitsev 2.6.2.133 | $y'^{3} (-A y/x^{2} + 2 x/y^{2}) + y'' = 0$ | 2 | 1 | (-x/y<sup>3</sup>, y<sup>-2</sup>) |
| Polyanin-Zaitsev 2.6.2.50 | $y'^{3} (-A x y - B/x^{3}) + y'' = 0$ | 3 | 0 | – |
| Polyanin-Zaitsev 2.6.2.43 | $y'^{3} (-A x y - B) + y'' = 0$ | 8 | 0 | – |
| Polyanin-Zaitsev 2.6.2.146 | $y'^{3} (-A y^{3/2}/x^{5/2} + 12 x/y^{2}) + y'' = 0$ | 2 | 1 | (-3 x/y<sup>7</sup>, y<sup>-6</sup>) |
| Polyanin-Zaitsev 2.6.2.140 | $y'^{3} (-A y^{3}/x^{4} + 6 x/y^{2}) + y'' = 0$ | 2 | 1 | (3 x y<sup>5</sup>, y<sup>6</sup>) |
| Polyanin-Zaitsev 2.6.3.77 | $A y'/x - A y/x^{2} + y'' = 0$ | 8 | 3 | (0, x<sup>-A</sup>), (y, -A y<sup>2</sup>/x), (x<sup>A + 1</sup> y, x<sup>A</sup> y<sup>2</sup>) ... |
| Polyanin-Zaitsev 2.6.3.9 | $A x y' - A y + y'' = 0$ | 8 | 2 | – |
| Polyanin-Zaitsev 2.6.3.25 | $A y y'/x^{2} - A y^{2}/x^{3} + y'' = 0$ | 2 | 1 | (x log(x), y log(x) - y - x/A) |
| Polyanin-Zaitsev 2.6.3.26 | $A x^{2} y'^{3}/y^{3} - A x y'^{2}/y^{2} + y'' = 0$ | 2 | 1 | (x log(y) - x - y/A, y log(y)) |
| Polyanin-Zaitsev 2.6.3.78 | $A x y'^{3}/y^{2} - A y'^{2}/y + y'' = 0$ | 8 | 3 | (y<sup>-A</sup>, 0), (-A x<sup>2</sup>/y, x), (x y<sup>A + 1</sup>, y<sup>A + 2</sup>) ... |
| Polyanin-Zaitsev 2.6.3.10 | $A x y'^{3} - A y y'^{2} + y'' = 0$ | 8 | 2 | – |
| Dresner Problem 3.6 | $4 x^{2} y y' + x y'' - y' = 0$ | 2 | 1 | (1/x, 0) |
| Dresner Problem 3.13 | $x^{2} y'' + x y' - 1 = 0$ | 8 | 2 | (0, log(x)) |
| Zwillinger (82.13) | $y'' - (a y'^{3} + b y'^{2} + y' (1 + b^{2}/(3 a)) + b/(3 a) + b^{3}/(27 a^{2}))/x = 0$ | 8 | 3 | – |
| Ibragimov-Meleshko (5.1): linearizable third-order ODE | $-y'' (6 y'/y + 3/x) + y''' + 6 y'^{3}/y^{2} + 6 y'^{2}/(x y) + 6 y'/x^{2} + 6 y/x^{3} = 0$ | 7 | 3 | (-1, y/x), (0, x y<sup>2</sup>), (0, x<sup>2</sup> y<sup>2</sup>) ... |
| Ibragimov-Meleshko (5.5): linearizable third-order ODE | $-y + 2 y' - 3 y'' + y''' - 3 y'^{2}/y + 3 y' y''/y = 0$ | 5 | 2 | – |
| Ibragimov-Meleshko (5.11) | $-x y'^{5} + y' y''' - 3 y''^{2} = 0$ | 5 | 2 | (e<sup>-y</sup>, 0), (e<sup>y/2</sup> cos(√3 y/2), 0), (e<sup>y/2</sup> sin(√3 y/2), 0) |
| Ibragimov, Selected Works I, Example 21.10 | $y'' - (a y'^{3} + b y'^{2} + y' (1 + b^{2}/(3 a)) + b/(3 a) + b^{3}/(27 a^{2}))/x = 0$ | 8 | 3 | – |
| Ibragimov, Selected Works I, Example 21.12 | $-k/y^{3} + y + y'' = 0$ | 3 | 1 | (sin(2 x), y cos(2 x)), (-cos(2 x), y sin(2 x)) |
| Ibragimov-Wessels-Ellis (2.1) | $ω^{2} q + q'' = 0,\quad -Q ω^{2} + Q'' = 0$ | 7 | 3 | (0, 0, Q), (0, cos(ω r), 0), (0, sin(ω r), 0) ... |
| Ibragimov-Wessels-Ellis (2.1) | $C q/r^{2} + q'' = 0,\quad -C Q/r^{2} + Q'' = 0$ | 7 | 3 | (0, 0, Q), (0, r<sup>1/2 - √(1 - 4 C)/2</sup>, 0), (0, r<sup>√(1 - 4 C)/2 + 1/2</sup>, 0) ... |
| Ibragimov-Wessels-Ellis (2.1) | $C q/(r^{2} + 1)^{2} + q'' = 0,\quad -C Q/(r^{2} + 1)^{2} + Q'' = 0$ | 7 | 3 | (0, 0, Q), (r<sup>2</sup> + 1, q r, Q r) |
| Ibragimov-Wessels-Ellis (4.10) | $ω^{2} q/(a^{2} r^{2} - 2 a r + 1)^{2} + q'' = 0,\quad -Q ω^{2}/(a^{2} r^{2} - 2 a r + 1)^{2} + Q'' = 0$ | 7 | 3 | (0, 0, Q), (a<sup>2</sup> r<sup>2</sup> - 2 a r + 1, a<sup>2</sup> q r, Q a<sup>2</sup> r) |
| Ibragimov-Khabirov (4.9) | $y'' + y'^{2}/y + 3 y'/x = 0$ | 8 | 2 | (0, 1/y), (x<sup>3</sup>, 0), (0, 1/(x<sup>2</sup> y)) ... |
| Ibragimov (2.10) | $y' (1 - 2/x^{2}) + y'' - 2 y/x^{2} = 0$ | 8 | 1 | (0, e<sup>-x</sup>) |
| Ibragimov-Meleshko (4.97) | $y^{3} (x + 1) + y'' - 3 y'^{2}/y = 0$ | 8 | 1 | (0, y<sup>3</sup>), (0, x y<sup>3</sup>), (1, -x<sup>2</sup> y<sup>3</sup>/2) ... |
| Ibragimov-Meleshko-Suksern (4.1) | $x^{2} y (y + 2 y'''') + 8 x^{2} y' y''' + 6 x^{2} y''^{2} + 16 x y y''' + 48 x y' y'' + 24 y y'' + 24 y'^{2} = 0$ | 6 | 1 | (1, -y/x) |
| Ibragimov-Meleshko-Suksern (4.6) | $y^{3} y'''' + y^{2} y' y''' (4 a - 4) + y^{2} y''^{2} (3 a - 3) + y y'^{2} y'' (a - 2) (6 a - 6) + y'^{4} (a - 3) (a - 2) (a - 1) = 0$ | 8 | 4 | (0, y<sup>1 - a</sup>), (0, x y<sup>1 - a</sup>), (0, x<sup>2</sup> y<sup>1 - a</sup>) ... |
| Ibragimov-Meleshko-Suksern (4.13) | $y'''' - 10 y'' y'''/y' + (-x y'^{7} - y'^{6} + 15 y''^{3})/y'^{2} = 0$ | 6 | 2 | – |

</details>
