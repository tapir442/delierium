# SPDE (REDUCE): the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#spde-reduce), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Entries that differ (401)

### Wrong η components (222)

SPDE (version of November 1986) computes wrong η components in today's REDUCE, by its own result(): y'' = 0 gives x<sup>2</sup> d/dx - x y d/dy instead of + x y d/dy. The dimension is right, the generators are not.

<details><summary>The 222 entries</summary>


| entry | equation | dimension | rejected | missing | closed |
|---|---|---:|---|---|---|
| y'' = 0 | $y'' = 0$ | 8 | (-x<sup>2</sup>, x y), (x y, -y<sup>2</sup>) | (x<sup>2</sup>, x y), (x y, y<sup>2</sup>) | no |
| Arrigo 2.18 | $x y^{4} + y y' + y'' = 0$ | 1 | (1, 1/3) | (x, -y) | yes |
| modified Emden family, k = 1/3 | $y^{3} + y y'/3 + y'' = 0$ | 2 | (x/54, 1/162) | (x, -y) | yes |
| Schwarz Example 5.15, (5.32) | $x^{6} y y' y'' - 2 x^{6} y'^{3} + 2 x^{5} y y'^{2} + y^{5} = 0$ | 3 | (1, 3/2), (x, 0), (0, y) | – | no |
| Schwarz Example 5.17 | $-9 x^{5} y'^{4} + 8 x y^{6} y'' - 16 x y^{5} y'^{2} + 16 y^{6} y' = 0$ | 3 | (1, 2/3), (x, 0), (0, y) | – | no |
| Schwarz Example 5.18 | $y^{3} + y^{2} y'' + y'^{2} y'' = 0$ | 2 | (0, 1) | (0, y) | yes |
| Schwarz Example 5.34 | $(y''' + 3 y''/x) (y'^{3} - 3 y y'^{2}/x + 3 y^{2} y'/x^{2} - y^{3}/x^{3}) + x^{-8} = 0$ | 3 | (0, 1), (1, -y/(2 x)), (x, y) | – | no |
| Schwarz Example 5.36 | $x^{2} y^{4} y' y''' - 4 x^{2} y^{4} y''^{2} + 10 x^{2} y^{3} y'^{2} y'' - 10 x^{2} y^{2} y'^{4} + 2 x^{2} y'^{4} - 10 x y^{4} y' y'' + 20 x y^{3} y'^{3} - 10 y^{4} y'^{2} = 0$ | 3 | (0, 1), (1, 0) | – | yes |
| Schwarz Example 5.38 | $x^{6} y'^{2} y''^{2} + 4 x^{5} y'^{3} y'' + 4 x^{4} y'^{4} + x^{2} y' y''' + x^{2} y''^{2} + 10 x y' y'' + 10 y'^{2} = 0$ | 3 | (-1, y), (x, 0) | – | no |
| Blasius equation | $y y'' + y''' = 0$ | 2 | (x, 1) | (x, -y) | yes |
| Ermakov-Pinney equation | $y'' - 1/y^{3} = 0$ | 3 | (-2 x, 1), (-x<sup>2</sup>, x) | (2 x, y), (x<sup>2</sup>, x y) | yes |
| Chazy equation | $-2 y y'' + 3 y'^{2} + y''' = 0$ | 3 | (x, y), (x<sup>2</sup>/2, x y + 3) | (x, -y), (x<sup>2</sup>, -2 x y - 6) | no |
| Arrigo Exercises 2.6, 1 (i) | $y y'' - y'^{2} + y''' = 0$ | 2 | (-x, 1) | (x, -y) | yes |
| Arrigo Exercises 2.6, 1 (iii) | $y''' - 1/y^{3} = 0$ | 2 | (x, 3/4) | (4 x, 3 y) | yes |
| Arrigo Exercises 2.6, 3 | $((y/y')'' y y')' = 0$ | 3 | (0, 1) | (0, y) | yes |
| Lane-Emden equation, n = 5 | $y^{5} + y'' + 2 y'/x = 0$ | 1 | (2, 1/x) | (x, -y/2) | yes |
| Schwarz canonical form 6.29 | $v''^{3} + v''' = 0$ | 4 | (-2 u/3, v) | (2 u/3, v) | yes |
| Olver 2.65 | $u'^{5} u''' - 3 u'^{4} u''^{2} - u''^{3} = 0$ | 4 | (x, -2 u/3) | (3 x/2, u) | yes |
| heat equation with power source | $-u^{2} + u_{t} - u_{xx} = 0$ | 3 | (x/2, t, 1) | (x, 2 t, -2 u) | yes |
| u<sub>t</sub> = u<sub>xx</sub> - 2u<sup>3</sup> | $2 u^{3} + u_{t} - u_{xx} = 0$ | 3 | (x/2, t, -1/2) | (x, 2 t, -u) | yes |
| Harry Dym equation | $-u^{3} u_{xxx} + u_{t} = 0$ | 5 | (x<sup>2</sup>/4, 0, x/2), (0, -t, 1/3), (-x/2, -t, -1/6) | (x, 0, u), (x<sup>2</sup>, 0, 2 u x), (0, 3 t, -u) | yes |
| modified KdV equation | $u^{2} u_{x} + u_{t} + u_{xxx} = 0$ | 3 | (-x, -3 t, 1) | (x, 3 t, -u) | yes |
| nonlinear diffusion u<sub>t</sub> = (u<sup>2</sup> u<sub>x</sub>)<sub>x</sub> | $-(u^{2} u_{x})_{x} + u_{t} = 0$ | 4 | (0, -2 t, 1), (x, -2 t, 0) | (x, 2 t, 0), (x, 0, u) | yes |
| Baumann 5.6.8: Eggers' jet model, capillary pressure gam/h | $(gam/h)_{z}/ρ - 3 (h^{2} v_{z})_{z} η/h^{2} + ψ + v v_{z} + v_{t} = 0,\quad h v_{z}/2 + h_{t} + h_{z} v = 0$ | 4 | (3 ψ t<sup>2</sup>/2 - z, -2 t, 3 ψ t + v, -2) | (-3 ψ t<sup>2</sup>/4 + z/2, t, -3 ψ t/2 - v/2, h) | yes |
| Al-Shomrani: generalized Ito system | $u_{t} - v_{x} = 0,\quad 6 (p w)_{x} + 6 (u v)_{x} + v_{t} + 2 v_{xxx} = 0,\quad -3 u w_{x} + w_{t} - w_{xxx} = 0,\quad p_{t} - 3 p_{x} u - p_{xxx} = 0$ | 4 | (-x/4, -3 t/4, u/2, 1, 0, 3 p/2) | (x, 3 t, -2 u, -4 v, 0, -6 p) | yes |
| CRC 2, 14.1.3.1: nonlinear elasticity, homogeneous | $-(v_{x}/(v_{x}^{2} + w_{x}^{2})^{m})_{x} + v_{tt} = 0,\quad -(w_{x}/(v_{x}^{2} + w_{x}^{2})^{m})_{x} + w_{tt} = 0$ | 9 | (x, m t - t, 0, 0), (0, -m t, v, -w), (0, 0, w, v) | (x, t, v, w), (0, m t, v, w), (0, 0, -w, v) | no |
| CRC 2, 16.20.4: plasma with Boltzmann electrons | $-E k + U U_{x} + U_{t} = 0,\quad (N U)_{x} + N_{t} = 0,\quad -E a n + n_{x} = 0,\quad E_{x} - 4 π (N c + b n) = 0$ | 4 | (-x, -t, 0, 2, 2, 1) | (x, t, 0, -2 N, -2 n, -E) | yes |
| CRC 2, 17.3 | $ph ps^{2} + I ps_{t} + ps_{xx} = 0,\quad ph^{2} ps - I ph_{t} + ph_{xx} = 0$ | 5 | (t/2, 0, I x/4, -I x/4), (0, 0, -1/8, 1/8), (x/2, t, -3/4, -1/4) | (0, 0, ps, -ph), (x, 2 t, -ps, -ph), (2 t, 0, I ps x, -I ph x) | yes |
| PDE-FIND | $a (a^{2} + b^{2}) + a_{xx}/2 - b_{t} = 0,\quad a_{t} + b (a^{2} + b^{2}) + b_{xx}/2 = 0$ | 5 | (x/2, t, a/2, -b/2), (t, 0, b x, a x), (0, 0, b, a) | (0, 0, -b, a), (x, 2 t, -a, -b), (t, 0, -b x, a x) | no |
| PDEBench 1D_CFD | $(ρ v)_{x} + ρ_{t} = 0,\quad p_{x}/ρ + v v_{x} + v_{t} = 0,\quad 5 p v_{x}/3 + p_{t} + p_{x} v = 0$ | 6 | (x, -t, 0, 0, 0), (0, t, 2 ρ, v, 0), (0, 0, ρ/3, 0, 1/3) | (x, t, 0, 0, 0), (0, t, 2 ρ, -v, 0), (0, 0, ρ, 0, p) | no |
| The Well, euler_multi_quadrants: 2D compressible Euler | $ρ (u_{x} + v_{y}) + ρ_{t} + ρ_{x} u + ρ_{y} v = 0,\quad p_{x}/ρ + u u_{x} + u_{t} + u_{y} v = 0,\quad p_{y}/ρ + u v_{x} + v v_{y} + v_{t} = 0,\quad gam p (u_{x} + v_{y}) + p_{t} + p_{x} u + p_{y} v = 0$ | 9 | (-y, -x, 0, 0, v, u, 0), (t, 0, 0, 0, -1, 0, 0), (x, -y, -t, 0, 0, 0, 0) ... | (t, 0, 0, 0, 1, 0, 0), (0, t, 0, 0, 0, 1, 0), (y, -x, 0, 0, v, -u, 0) ... | no |
| EqWorld 1.4.1 | $a k (a^{2} + b^{2}) + a_{xx} - b_{t} = 0,\quad a_{t} + b k (a^{2} + b^{2}) + b_{xx} = 0$ | 5 | (x/2, t, a/2, -b/2), (2 t, 0, b x, a x), (0, 0, b/2, a/2) | (0, 0, -b, a), (2 t, 0, -b x, a x), (x, 2 t, -a, -b) | no |
| ReLie Example 5: 3D gas dynamics | $ρ (u_{x} + v_{y} + w_{z}) + ρ_{t} + ρ_{x} u + ρ_{y} v + ρ_{z} w = 0,\quad p_{x}/ρ + u u_{x} + u_{t} + u_{y} v + u_{z} w = 0,\quad p_{y}/ρ + u v_{x} + v v_{y} + v_{t} + v_{z} w = 0,\quad p_{z}/ρ + u w_{x} + v w_{y} + w w_{z} + w_{t} = 0,\quad gam p (u_{x} + v_{y} + w_{z}) + p_{t} + p_{x} u + p_{y} v + p_{z} w = 0$ | 13 | (0, -z, -y, 0, 0, 0, w, v, 0), (-z, 0, -x, 0, 0, w, 0, u, 0), (-x, -y, z, -t, 0, 0, 0, 0, 0) ... | (t, 0, 0, 0, 0, 1, 0, 0, 0), (0, t, 0, 0, 0, 0, 1, 0, 0), (0, 0, t, 0, 0, 0, 0, 1, 0) ... | no |
| ReLie Example 5 | $ρ (u_{x} + v_{y} + w_{z}) + ρ_{t} + ρ_{x} u + ρ_{y} v + ρ_{z} w = 0,\quad p_{x}/ρ + u u_{x} + u_{t} + u_{y} v + u_{z} w = 0,\quad p_{y}/ρ + u v_{x} + v v_{y} + v_{t} + v_{z} w = 0,\quad p_{z}/ρ + u w_{x} + v w_{y} + w w_{z} + w_{t} = 0,\quad 5 p (u_{x} + v_{y} + w_{z})/3 + p_{t} + p_{x} u + p_{y} v + p_{z} w = 0$ | 14 | (0, -z, -y, 0, 0, 0, w, v, 0), (z, 0, -x, 0, 0, -w, 0, u, 0), (t x, -t y, t z, t<sup>2</sup>, -3 ρ t, t u - x, -t v + y, t w - z, -5 t) ... | (t, 0, 0, 0, 0, 1, 0, 0, 0), (0, t, 0, 0, 0, 0, 1, 0, 0), (0, 0, t, 0, 0, 0, 0, 1, 0) ... | no |
| Baumann p. 299 | $6 λ u_{x} - 6 u^{2} u_{x} + u_{t} + u_{xxx} = 0$ | 3 | (-12 λ t - x, -3 t, 1) | (12 λ t + x, 3 t, -u) | yes |
| Baumann p. 301 | $μ u_{xxx} - ν u_{xx} + u u_{x} + u_{t} = 0$ | 3 | (-t, 0, 1) | (t, 0, 1) | yes |
| Hydon Example 3.4 | $y''' - 1/y^{3} = 0$ | 2 | (x, 3/4) | (x, 3 y/4) | yes |
| Hydon Example 5.2 | $y'''' - y''' (2 - 2 y')/y = 0$ | 3 | (x, 1), (x<sup>2</sup>, 2 x) | (x, y), (x<sup>2</sup>, 2 x y) | yes |
| Hydon Example 6.5 | $y''' - 2 y''^{2}/y' - y'^{2}/x - y''/x = 0$ | 2 | (1, 0) | (x, 0) | yes |
| Hydon Example 7.2 | $y''' - y''^{2} (3 y' - 1)/y'^{2} = 0$ | 4 | (x, -y) | (x, y) | yes |
| Hydon Example 7.7 | $-3 y y' + y''' = 0$ | 2 | (-x/2, 1) | (x, -2 y) | yes |
| Hydon Example 11.4 | $y''' + y''/y' - y''^{2}/x = 0$ | 2 | (1/2, y) | (x/2, y) | yes |
| Hydon Exercise 6.2 | $y'' - y y'/x^{3} + y^{2}/x^{4} = 0$ | 2 | (1, 2/(3 x<sup>3</sup>)), (x, 1/(3 x<sup>2</sup>)) | (x<sup>2</sup>, x y), (x, 2 y) | no |
| Hydon Exercise 6.5 | $y'' - y'^{2}/y + y^{2}/(x^{3} y') = 0$ | 2 | (1, 0), (0, 1) | (x, 0), (0, y) | yes |
| Bluman-Anco (3.194) | $((y/y')'' y y')' = 0$ | 3 | (0, 1) | (0, y) | yes |
| Bluman-Anco (3.245) | $-6 x y''^{3}/y'^{2} + y''' - 6 y''^{2}/y' = 0$ | 3 | (1, 0) | (x, 0) | yes |
| Bluman-Anco (3.499) | $y y' + y''' = 0$ | 2 | (-x/2, 1) | (x, -2 y) | yes |
| Bluman-Anco Exercise 3.5-4 | $-y y''^{3}/y'^{3} + y''' = 0$ | 3 | (0, 1) | – | yes |
| Bluman-Anco Exercise 3.5-6 | $y'''' - y' y'''/y = 0$ | 3 | (0, -1/6), (x/5, 1/15) | – | yes |
| Bluman-Kumei Exercise 4.2-8 | $-A^{2} u_{xx} (B + u)^{4} + u_{tt} = 0$ | 5 | (-x, t, 0) | (x, t, 0) | yes |
| Bluman-Kumei Exercise 5.2-1 | $(u^{2})_{xx} - u_{tt} + u_{xx} + u_{xxxx} = 0$ | 3 | (x/2, -t, u + 1/2) | (x, 2 t, -2 u - 1) | yes |
| Bluman-Kumei Exercise 6.4-6 | $(u_{x}/u^{2})_{x} - u_{t} = 0$ | 4 | (0, 2 t, 1), (x, -2 t, 0) | (x, 0, -u), (x, 2 t, 0) | yes |
| Bluman-Kumei Exercise 7.2-7 | $U U'' + 2 U''' = 0$ | 2 | (z, 1) | (z, -U) | yes |
| CRC 1, 10.4 | $-w_{t}^{3}/27 + w_{xx} = 0$ | 7 | (0, t, -3 w/2) | (x, 2 t, 2 w), (0, 2 t/3, w) | yes |
| CRC 1, 11.8 | $b u_{xxx} + g u u_{x} - μ u_{xx} + u_{t} = 0$ | 3 | (-g t, 0, 1) | (g t, 0, 1) | yes |
| CRC 1, 11.10 | $b u_{ttt} + u u_{x} + u_{t} = 0$ | 3 | (x, 0, 1) | (x, 0, u) | yes |
| CRC 1, 12.4 | $-(u_{x} e^{u})_{x} + u_{tt} = 0$ | 4 | (-x, t, 0), (-x/2, 0, 1) | (x, t, 0), (x, 0, 2) | yes |
| CRC 1, 12.4 | $-(k u_{x}/u^{4})_{x} + u_{tt} = 0$ | 5 | (2 x, 0, 1), (0, -t<sup>2</sup>, t) | (0, t<sup>2</sup>, t u), (2 x, 0, -u) | yes |
| CRC 1, 12.4 | $-k/w_{xx}^{3} + w_{tt} = 0$ | 9 | (0, -t<sup>2</sup>, t w), (-2 x/3, 0, w) | (x, t, 2 w), (2 x, 0, 3 w), (0, t<sup>2</sup>, t w) | no |
| APEBench phy<sub>kdv</sub> | $6 u u_{x} + u_{t} + u_{xxx} + u_{xxxx}/8 = 0$ | 3 | (-6 t, 0, 1) | (6 t, 0, 1) | yes |
| APEBench phy_burgers_sc, 2D | $u (u_{x} + u_{y})/8 + u_{t} - 3 u_{xx}/10000 - 3 u_{yy}/10000 = 0$ | 5 | (x, -y, 2 t, u), (t/8, -t/8, 0, -1) | (t/8, t/8, 0, 1), (x, y, 2 t, -u) | no |
| APEBench phy<sub>kdv</sub>, 2D | $6 u (u_{x} + u_{y}) + u_{t} + u_{xxx} + u_{xxxx}/8 + u_{yyy} + u_{yyyy}/8 = 0$ | 4 | (6 t, -6 t, 0, 1) | (6 t, 6 t, 0, 1) | yes |
| Gabel et al. 15 | $u_{t} - u_{xx} - 1/u = 0$ | 3 | (x/2, t, 1/2) | (x, 2 t, u) | yes |
| Gabel et al. 17 | $u^{2} + u_{t} - u_{xx} = 0$ | 3 | (x/2, t, 1) | (x, 2 t, -2 u) | yes |
| EqWorld 2.2.1 | $-(w w_{x})_{x} a + w_{tt} = 0$ | 4 | (-x/2, 0, 1) | (x, 0, 2 w), (0, t, -2 w) | yes |
| EqWorld 2.2.3 | $-(w_{x} e^{lam w})_{x} a + w_{tt} = 0$ | 4 | (-x, t, 0), (-lam x/2, 0, 1) | (x, t, 0), (lam x, 0, 2) | yes |
| EqWorld 3.3.1 | $(w_{y} (al w + be))_{y} + w_{xx} = 0$ | 4 | (x/2, 0, 1/al) | (0, y, 2 w + 2 be/al) | yes |
| EqWorld 3.3.2 | $(a w_{y} e^{be w})_{y} + w_{xx} = 0$ | 4 | (x, -y, 0), (0, -be y/2, 1) | (x, y, 0), (0, y, 2/be) | yes |
| EqWorld 4.1.1 | $a w_{x} w_{xx} + w_{yy} = 0$ | 6 | (x, -3 y/2, 0), (0, y/2, w) | (0, y, -2 w) | yes |
| EqWorld 4.2.2 | $-A - w_{xx} w_{yy} + w_{xy}^{2} = 0$ | 9 | (-x, 0, w) | (x, y, 2 w) | yes |
| EqWorld 5.1.3 | $6 sig w^{2} w_{x} + w_{t} + w_{xxx} = 0$ | 3 | (-x, -3 t, 1) | (x, 3 t, -w) | yes |
| EqWorld 6.1.1 | $(w w_{x})_{x} + w_{tt} + w_{xxxx} = 0$ | 3 | (x/2, -t, 1) | (x, 2 t, -2 w) | yes |
| EqWorld 6.1.2 | $-a (w_{xxxx} + 2 w_{xxyy} + w_{yyyy}) - w_{x} (w_{xxy} + w_{yyy}) + w_{y} (w_{xxx} + w_{xyy}) = 0$ | 5 | (y, x, 0), (x, -y, 0) | (x, y, 0), (y, -x, 0) | no |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 12 | $-δ u_{xx} e^{2 u_{x}} - 2 ε2 x + u_{tt} - e^{u_{x}} = 0$ | 5 | (-x, 0, u + x), (1, 0, -ε2 t<sup>2</sup>) | (x, 0, u + x), (1, 0, ε2 t<sup>2</sup>) | no |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 17 | $-δ u_{xx}/u_{x} + u_{tt} - 2 x - 2 \log(u_{x}) = 0$ | 5 | (0, -t/2, t<sup>2</sup> + u) | (0, t, 2 t<sup>2</sup> + 2 u) | no |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 19 | $-δ u_{xx}/u_{x}^{4} - ν/(u_{x}^{3} x) + u_{tt} = 0$ | 6 | (2, 0, u), (0, -t<sup>2</sup>, t u), (1, t, 0) | (0, 2 t, u), (0, t<sup>2</sup>, t u), (2 x, 0, u) | no |
| Vaneeva, Bihlo, Popovych 14a | $-ε u_{xx}/u^{4} - ε1/u^{3} + u_{tt} = 0$ | 4 | (0, t<sup>2</sup>, t), (0, -t, -1/2) | (0, 2 t, u), (0, t<sup>2</sup>, t u) | yes |
| Vaneeva, Bihlo, Popovych 14d | $-ε u^{4} u_{xx} - ε1 u + u_{tt} = 0$ | 4 | (-x<sup>2</sup>, 0, x), (-x, 0, 1/2) | (2 x, 0, u), (x<sup>2</sup>, 0, u x) | yes |
| Vaneeva, Bihlo, Popovych 15a | $-ε u_{xx}/u^{4} - ν/(u^{3} x^{2}) + u_{tt} = 0$ | 4 | (0, -t<sup>2</sup>, t), (-1/2, t, -1/4), (-1/2, 0, 1/4) | (0, 2 t, u), (0, t<sup>2</sup>, t u), (2 x, 0, -u) | yes |
| Vaneeva, Bihlo, Popovych 19a | $-ε u_{xx}/u^{4} + u_{tt} = 0$ | 5 | (2 x, 0, 1), (0, -t<sup>2</sup>, t) | (0, 2 t, u), (0, t<sup>2</sup>, t u), (2 x, 0, -u) | yes |
| Vaneeva, Bihlo, Popovych 19d | $-ε u^{4} u_{xx} + u_{tt} = 0$ | 5 | (x<sup>2</sup>, 0, x), (2 x, 0, 1), (-x, t, 0) | (x, t, 0), (2 x, 0, u), (x<sup>2</sup>, 0, u x) | yes |
| Popovych, Ivanova 3.6c | $-(u_{x}/u)_{x} + u_{t} e^{g x} = 0$ | 4 | (0, t, 1), (-x/g, -2 t/g, x) | (0, t, u), (1, 0, -g u), (x, 2 t, -g u x) | yes |
| Lahno, Zhdanov, Magda (6.10) | $u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 5 | (x, t, 1/2), (0, 0, 1/2), (0, 0, x/2) | (0, 0, u x), (0, 0, u) | yes |
| Lahno, Zhdanov, Magda III.1 | $-k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 1, k x<sup>2</sup>/2), (0, 0, -x/2), (0, 0, -1/2) | (0, 1, -k u x<sup>2</sup>/2), (0, 0, u x), (0, 0, u) | yes |
| Lahno, Zhdanov, Magda IV | $-k u/t^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (x, 1, 1/2), (0, 0, 1/2), (0, 0, x/2) | (x, t, 0), (0, 0, u x), (0, 0, u) | yes |
| Lahno, Zhdanov, Magda V | $-c u/(-k t + x)^{2} + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (x, t, 1/2), (0, 0, 1/2), (0, 0, x/2) | (0, 0, u x), (0, 0, u) | yes |
| Bollati, Borrego Rodriguez, Briozzo 4.1 | $-(k u_{x})_{x} + u_{t}/u^{2} = 0$ | 4 | (0, -2 t, 1), (x, -2 t, 0) | (x/2, t, 0), (x, 0, u) | yes |
| Bollati, Borrego Rodriguez, Briozzo 1.3 | $-u_{xx} + u_{t}/u^{4} = 0$ | 5 | (0, -4 t, 1), (x<sup>2</sup>, 0, x) | (x, 0, u/2), (x<sup>2</sup>, 0, u x) | yes |
| Zhdanov 2005, dimension 5 | $u_{t} - u_{xx}/u^{4} + 2 u_{x}^{2}/u^{5} = 0$ | 5 | (0, 4 t, 1), (-x<sup>2</sup>, 0, x) | (-2 x, 0, u), (-x<sup>2</sup>, 0, u x) | yes |
| Gungor, Lahno, Zhdanov (4.11) | $-lam u_{x}/x^{2} + u_{t} - u_{xxx} + 3 u_{xx}^{2}/(2 u_{x}) = 0$ | 5 | (1/3, t, 0) | (x/3, t, 0) | yes |
| Nadjafikhah et al. | $-u^{4} (u_{xx} + u_{yy}) + u_{tt} = 0$ | 6 | (0, 0, t, 1/2), (-x, -y, 0, 1/2) | (x, y, 0, u/2), (0, 0, t, -u/2) | yes |
| Fornberg-Whitham equation | $u u_{x} - u u_{xxx} + u_{t} - 3 u_{x} u_{xx} + u_{x} - u_{xxt} = 0$ | 3 | (t, 0, 1/2) | (t, 0, 1) | yes |
| mGVE (D = d/dt + u d/dx) | $be u_{x} + p u u_{x} + q u u_{x} + q u_{t} + u^{2} u_{xxx} + 2 u u_{txx} + 4 u u_{x} u_{xx} + u_{t} u_{xx} + u_{ttx} + 3 u_{tx} u_{x} + u_{x}^{3} = 0$ | 3 | ((2 be t + p x)/(p q), -t, (-2 be - 2 p u)/p) | (be t + p x/2, -p t/2, be + p u) | yes |
| mGVE, p = be = 0 | $q u u_{x} + q u_{t} + u^{2} u_{xxx} + 2 u u_{txx} + 4 u u_{x} u_{xx} + u_{t} u_{xx} + u_{ttx} + 3 u_{tx} u_{x} + u_{x}^{3} = 0$ | 4 | (x, -t, -2 u), (-t, 0, 1) | (t, 0, 1), (x, -t, 2 u) | no |
| MEE circular rod | $-c^{2} u_{xx}^{2}/2 - c^{2} u_{xx} - n u_{ttxx} + u_{tt} = 0$ | 7 | (0, t/2, c<sup>2</sup> t<sup>2</sup>/2 + u + x<sup>2</sup>/2) | (0, t, -c<sup>2</sup> t<sup>2</sup> - 2 u - x<sup>2</sup>) | yes |
| Hashemi, Baleanu 1.1.4 | $a1 u u_{x} - a2 u_{xx} + a3 u_{xxx} + a4 u_{xxxx} + u_{t} = 0$ | 3 | (-a1 t, 0, 1) | (a1 t, 0, 1) | yes |
| Kamke 6.1 | $-y^{2} + y'' = 0$ | 2 | (x, 1) | – | yes |
| Kamke 6.2 | $-6 y^{2} + y'' = 0$ | 2 | (x, 1) | – | yes |
| Kamke 6.7 | $-a y^{3} + y'' = 0$ | 2 | (-x, 1) | – | yes |
| Kamke 6.30 | $-y^{3} + y y' + y'' = 0$ | 2 | (x/6, 1/18) | – | yes |
| Kamke 6.42 | $-2 a y y' + y'' = 0$ | 2 | (-x, 1/3) | – | yes |
| Kamke 6.43 | $a y y' + b y^{3} + y'' = 0$ | 2 | (x/6, 1/18) | – | yes |
| Kamke 6.92 | $x^{3} (-y^{3} + y y' + y'') + 12 x y + 24 = 0$ | 1 | (1, 1) | – | yes |
| Kamke 6.104 | $-a + y y'' = 0$ | 2 | (x, 1) | – | yes |
| Kamke 6.105 | $-a x + y y'' = 0$ | 1 | (2/3, 1) | – | yes |
| Kamke 6.106 | $-a x^{2} + y y'' = 0$ | 1 | (1/2, 1) | – | yes |
| Kamke 6.188 | $-a + y^{2} y'' = 0$ | 2 | (3 x/2, 1) | – | yes |
| Kamke 6.205 | $-a + x y^{2} y'' = 0$ | 2 | (3, 1), (x, x) | – | no |
| Kamke 6.209 | $-a + y^{3} y'' = 0$ | 3 | (-2 x, 1), (-x<sup>2</sup>, x) | – | yes |
| Kamke 6.219 | $d y + y'' (a x^{2} + 2 b x + c + y^{2})^{2} = 0$ | 1 | ((-a x<sup>2</sup> - 2 b x - c)/b, (a x + b)/b) | (a x<sup>2</sup> + 2 b x + c, y (a x + b)) | yes |
| Kamke 6.226 | $-x^{2} y y' - x y^{2} + y' y'' = 0$ | 1 | (0, 1) | – | yes |
| Kamke 6.229 | $a x^{3} y' y'' + b y^{2} = 0$ | 2 | (0, 1), (1, 0) | – | yes |
| Kamke 6.232 | $y^{3} + y'' (y^{2} + y'^{2}) = 0$ | 2 | (0, 1) | – | yes |
| Kamke 6.233 | $-b + y'' (a (x y' - y) + y'^{2}) = 0$ | 1 | (1/4, 1/2) | – | yes |
| Kamke 7.3 | $-y y'' + y'^{2} + y''' = 0$ | 2 | (-x, 1) | – | yes |
| Kamke 7.4 | $a y y'' + y''' = 0$ | 2 | (x, 1) | – | yes |
| Kamke 7.7 | $y^{3} y' + y y''' - y' y'' = 0$ | 2 | (-x, 1) | – | yes |
| CRC 2, 9.3.1, glacier with slipping, case 2(i) | $-(H^{2} (H ((A x)_{x} + H_{x}))^{α} + H k (H ((A x)_{x} + H_{x}))^{α + 1})_{x} + H_{t} = 0$ | 3 | (x, -α t, 1) | (x, -α t, H) | yes |
| CRC 3, 8.3.3, L4;3 | $-C y''^{(b - 2)/(b - 1)} + y''' = 0$ | 4 | (2 b x - 4 x, -4 b y + x<sup>2</sup> + 8 y) | (x, y (b + 1)) | yes |
| CRC 3, 9.1.1.2 | $-A/u^{3} + u'' = 0$ | 3 | (-2 θ, 1), (-θ<sup>2</sup>, θ) | (θ<sup>2</sup>, θ u), (2 θ, u) | yes |
| Abd-el-Malek, Amin, Table 3.2 | $(u^{2})_{x} α - b t u_{xxx} + u_{t} + u_{xx} = 0$ | 3 | (t, 0, -1/(2 α)), (t x, 1, (2 α t u - x)/(2 α)) | (t, 0, 1/(2 α)), (t x, t<sup>2</sup>, (-2 α t u + x)/(2 α)) | no |
| Abd-el-Malek, Amin, Table 3.3 | $(u^{2})_{x} α - b u_{xxx} + u_{t} + u_{xx} = 0$ | 3 | (-2 α t, 0, 1) | (t, 0, 1/(2 α)) | yes |
| Lu, Zhang (1) | $u_{t} u_{xx} + u_{tt} - u_{tx} u_{x} - 1 = 0$ | 5 | (-3 x/4, t/2, u), (t/2, 0, x) | (-t/2, 0, x), (3 x/2, t, 2 u) | no |
| Aliyu et al. (1): sixth-order Ramani equation | $-15 u_{t} u_{xx} - 5 u_{tt} + 45 u_{x}^{2} u_{xx} - 15 u_{x} u_{xt} + 15 u_{x} u_{xxxx} + 15 u_{xx} u_{xxx} - 5 u_{xxxt} + u_xxxxxx = 0$ | 4 | (-x/2, -3 t, u) | (x, 3 t, -u) | yes |
| Huang, Li, Yu, Table 1.6 | $-(d u_{x}/u^{4})_{x} + (u_{xxx}/u^{4})_{x} - f/u^{3} + u_{tt} = 0$ | 4 | (2 t, 0, 1), (t<sup>2</sup>, 0, t) | (t, 0, u/2), (t<sup>2</sup>, 0, t u) | yes |
| Huang, Li, Yu, Table 1.9 | $-(0)_{x} + (u_{xxx}/u^{4})_{x} + u_{tt} = 0$ | 5 | (2 t, 0, 1), (t<sup>2</sup>, 0, t) | (t, 0, u/2), (t<sup>2</sup>, 0, t u), (0, -x, u) | yes |
| Samina et al. (2) | $r (n + w)^{m} + w_{xx} w_{yy} - w_{xy}^{2} = 0$ | 6 | (0, -m y/2, 1) | (0, y (2 - m)/2, n + w) | yes |
| Marquez, Bruzon, case 2 | $-(((f1 + u)^{p})_{x} c_{1})_{x} - (u_{tx} (b1 x + b2))_{x} + u_{tt} = 0$ | 2 | (1/b1, t, 0) | (b1 x + b2, b1 t, 0) | yes |
| Gungor Example 5.6 | $-u^{4} u_{xx} + u_{t} = 0$ | 5 | (0, -4 t, 1), (x<sup>2</sup>, 0, x) | (x, 0, u/2), (x<sup>2</sup>, 0, u x) | yes |
| Bakkaloglu (10) | $x y y' + y^{2} + 3 y'' = 0$ | 1 | (1, 1/(9 x)) | (x, -2 y) | yes |
| GeM (4.2) | $-A y''^{3}/x^{3} + y''' = 0$ | 3 | (-1/3, y) | (x, 3 y) | yes |
| GeM (4.3) | $(R V)_{x} + R_{t} = 0,\quad P_{x} + R (V V_{x} + V_{t}) = 0,\quad 3 P V_{x} + P_{t} + P_{x} V = 0$ | 7 | (-t x, -t<sup>2</sup>, -V t + x, 3 t, R t), (t, 0, -1, 0, 0), (0, t, V, 0, 2 R) ... | (t, 0, 1, 0, 0), (x, 0, V, P, -R), (0, 0, 0, P, R) ... | no |
| Tarayrah, Cheviakov (6.24) | $-ε (2 y y'' + 2 y'^{2}) + y'' + y'''' = 0$ | 2 | (x/2, (2 ε y - 1)/(2 ε)) | (-ε x, 2 ε y - 1) | yes |
| Cheviakov plasma (1) | $-B2 (-B1_{y} + B2_{x}) + B3 (B1_{z} - B3_{x}) - P_{x} = 0,\quad B1 (-B1_{y} + B2_{x}) - B3 (-B2_{z} + B3_{y}) - P_{y} = 0,\quad -B1 (B1_{z} - B3_{x}) + B2 (-B2_{z} + B3_{y}) - P_{z} = 0,\quad B1_{x} + B2_{y} + B3_{z} = 0$ | 9 | (-x, y, z, 0, 0, 0, 0), (-x/2, y/2, z/2, -B1/2, -B2/2, -B3/2, P), (y, x, 0, -B2, B1, 0, 0) ... | (y, -x, 0, B2, -B1, 0, 0), (z, 0, -x, B3, 0, -B1, 0), (x, y, z, 0, 0, 0, 0) ... | no |
| LieNLSD: 2D cubic Schroedinger equation as a real system | $-u^{2} v + u_{t} - v^{3} + v_{xx}/2 + v_{yy}/2 = 0,\quad u^{3} + u v^{2} - u_{xx}/2 - u_{yy}/2 + v_{t} = 0$ | 9 | (t, x/2, y/2, u/2, v/2), (0, t, 0, v x, -u x), (0, 0, t, v y, -u y) ... | (-2 t, -x, -y, u, v), (0, t, 0, -v x, u x), (0, 0, t, -v y, u y) ... | yes |
| Paliathanasis Φ<sub>A</sub> | $-(u_{t} u_{x})_{xx} α - (u_{x} u_{xt})_{x} b + u_{ttt} - u_txxxx = 0$ | 4 | (-x, -2 t, -u) | (x/2, t, -u/2) | yes |
| Paliathanasis Φ<sub>A</sub>, α = 0 | $-(u_{x} u_{xt})_{x} b + u_{ttt} - u_txxxx = 0$ | 6 | (-x, -2 t, -u) | (-x, -2 t, u) | yes |
| Paliathanasis Φ<sub>B</sub> | $-(u_{t} u_{x})_{xx} α - (u_{x} u_{xt})_{x} b + u_{ttt} - u_{txx} - u_txxxx = 0$ | 4 | (α x/2 + b x/2, α t + b t, α u/2 + b u/2 + x) | (x (-α - b), t (-2 α - 2 b), u (α + b) + 2 x) | yes |
| Al-Shomrani generalized Ito system (Tam et al.), v<sub>t</sub> = 2 v<sub>xxx</sub> - 6 (u v)<sub>x</sub> - 6 (w p)<sub>x</sub> | $u_{t} - v_{x} = 0,\quad 6 (p w)_{x} + 6 (u v)_{x} + v_{t} - 2 v_{xxx} = 0,\quad -3 u w_{x} + w_{t} - w_{xxx} = 0,\quad p_{t} - 3 p_{x} u - p_{xxx} = 0$ | 4 | (-x/4, -3 t/4, u/2, 1, 0, 3 p/2) | (-x/4, -3 t/4, u/2, v, 0, 3 p/2) | yes |
| Levi, Sekera, Winternitz | $40 y^{3} - 20 y y'' - 10 y'^{2} + y'''' = 0$ | 2 | (x, 1) | (x, -2 y) | yes |
| Levi, Sekera, Winternitz | $24 y^{3} - 18 y y'' - 9 y'^{2} + y'''' = 0$ | 2 | (x, 1) | (x, -2 y) | yes |
| Levi, Sekera, Winternitz | $6 y^{5} - 10 y^{2} y'' - 10 y y'^{2} + y'''' = 0$ | 2 | (x, 1) | (x, -y) | yes |
| Levi, Sekera, Winternitz | $y^{5} - 5 y^{2} y'' - 5 y y'^{2} + 5 y' y'' + y'''' = 0$ | 2 | (-x, 1) | (x, -y) | yes |
| Abuloha et al. L4;3 | $-α u''^{(b - 2)/(b - 1)} + u''' = 0$ | 4 | (2 b x - 4 x, -4 b u + 8 u + x<sup>2</sup>) | (x, u (b + 1)) | yes |
| Fushchych, Shtelen, Serov (3.7.4) | $-lam u^{4} u_{xx} + u_{t} = 0$ | 5 | (-4 t, 0, 1), (0, x<sup>2</sup>, x) | (4 t, 0, -u), (0, x<sup>2</sup>, u x) | yes |
| Levi, Sekera, Winternitz | $-y^{4} - y^{2} y' + 2 y y'' + y''' - y' y''/y = 0$ | 2 | (-x, 1) | (-x, y) | yes |
| Levi, Sekera, Winternitz | $24 y^{2} + y''' - y' y''/y = 0$ | 2 | (x, -3) | (-x/3, y) | yes |
| Levi, Sekera, Winternitz | $-2 al x y + be y'' - be y'^{2}/(2 y) + y'''' - 3 y' y''/y - 7 y''^{2}/(2 y) + 17 y'^{2} y''/(2 y^{2}) - 27 y'^{4}/(8 y^{3}) = 0$ | 1 | (0, 1/2) | (0, y) | yes |
| Levi, Sekera, Winternitz | $y'''' - 3 y' y''/y - 7 y''^{2}/(2 y) + 17 y'^{2} y''/(2 y^{2}) - 27 y'^{4}/(8 y^{3}) = 0$ | 2 | (0, 1/2) | (0, y) | yes |
| Levi, Sekera, Winternitz | $72 y^{2} y' - 18 y y''' - 36 y' y'' + y^{5} - (24 y^{3} - 18 y y'' - 9 y'^{2} + y'''')/x = 0$ | 1 | (1, 1/(4 x)) | (-x/2, y) | yes |
| Levi, Sekera, Winternitz | $5 y^{5}/2 - 5 y^{2} y'' - 5 y y'^{2}/2 + y'''' - 2 y' y'''/y - 3 y''^{2}/(2 y) + 2 y'^{2} y''/y^{2} = 0$ | 2 | (x, 1) | (-x, y) | yes |
| Voloshyn, Serov, Vaneeva Table 2.10 | $-(u_{x}/v^{2})_{x} + u_{t} = 0,\quad -(v_{x}/v^{2})_{x} + v_{t} = 0$ | 8 | (0, 2 t, 0, 1), (x, -2 t, 0, 0) | (x, 2 t, 0, 0), (-x, 0, u, v) | no |
| Ozemir, Gungor Table 1 L1 | $ep v (v^{2} + w^{2})/x - ga w (v^{2} + w^{2})/x + h1 v/x^{2} - h2 w/x^{2} + v_{xx} - w_{t} = 0,\quad ep w (v^{2} + w^{2})/x + ga v (v^{2} + w^{2})/x + h1 w/x^{2} + h2 v/x^{2} + v_{t} + w_{xx} = 0$ | 4 | (1/2, t, v/4, -w/4), (t, t<sup>2</sup>, t v/2 + w x<sup>2</sup>/4, -t w/2 + v x<sup>2</sup>/4), (0, 0, w/4, v/4) | (x, 2 t, -v/2, -w/2), (t x, t<sup>2</sup>, -t v/2 - w x<sup>2</sup>/4, -t w/2 + v x<sup>2</sup>/4), (0, 0, -w, v) | no |
| Ozemir, Gungor Table 1 L2 | $ep v (v^{2} + w^{2}) - ga w (v^{2} + w^{2}) - h2 w + v_{xx} - w_{t} = 0,\quad ep w (v^{2} + w^{2}) + ga v (v^{2} + w^{2}) + h2 v + v_{t} + w_{xx} = 0$ | 4 | (t, 0, w x, v x), (0, 0, w/2, v/2) | (t, 0, -w x/2, v x/2), (0, 0, -w, v) | yes |
| Ozemir, Gungor Table 1 L4 | $ep v (v^{2} + w^{2}) - ga w (v^{2} + w^{2}) - h2 w/t + v_{xx} - w_{t} = 0,\quad ep w (v^{2} + w^{2}) + ga v (v^{2} + w^{2}) + h2 v/t + v_{t} + w_{xx} = 0$ | 4 | (x/2, 1, v/2, -w/2), (2 t, 0, w x, v x), (0, 0, w/2, v/2) | (t, 0, -w x/2, v x/2), (x/2, t, -v/2, -w/2), (0, 0, -w, v) | no |
| Ozemir, Gungor (3.30) | $g1 v (v^{2} + w^{2})/x - g2 w (v^{2} + w^{2})/x + h1 v/x^{2} - h2 w/x^{2} + q1 v (v^{2} + w^{2})^{2} - q2 w (v^{2} + w^{2})^{2} + v_{xx} - w_{t} = 0,\quad g1 w (v^{2} + w^{2})/x + g2 v (v^{2} + w^{2})/x + h1 w/x^{2} + h2 v/x^{2} + q1 w (v^{2} + w^{2})^{2} + q2 v (v^{2} + w^{2})^{2} + v_{t} + w_{xx} = 0$ | 4 | (1/2, t, v/4, -w/4), (t, t<sup>2</sup>, t v/2 + w x<sup>2</sup>/4, -t w/2 + v x<sup>2</sup>/4), (0, 0, w/4, v/4) | (x/2, t, -v/4, -w/4), (t x, t<sup>2</sup>, -t v/2 - w x<sup>2</sup>/4, -t w/2 + v x<sup>2</sup>/4), (0, 0, -w, v) | no |
| Popovych, Ivanova, Eshraghi 3.1 | $al u/x^{2} - be v/x^{2} + u (u^{2} + v^{2})^{2} + u_{xx} - v_{t} = 0,\quad al v/x^{2} + be u/x^{2} + u_{t} + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 4 | (0, 0, v/8, u/8), (1/2, t, u/4, -v/4), (t, t<sup>2</sup>, t u/2 + v x<sup>2</sup>/4, -t v/2 + u x<sup>2</sup>/4) | (0, 0, -v, u) | no |
| Popovych, Ivanova, Eshraghi 3.4 | $u (u^{2} + v^{2})^{2} + u_{xx} - v - v_{t} = 0,\quad u + u_{t} + v (u^{2} + v^{2})^{2} + v_{xx} = 0$ | 4 | (t, 0, x/2, x/2), (0, 0, 1/4, 1/4) | (0, 0, -v, u) | yes |
| Boyko, Popovych, Shapoval | $x'' - y = 0,\quad y'' = 0$ | 8 | (0, t<sup>2</sup>/2, -1), (0, t<sup>3</sup>/6, -t), (t/4, 0, y/2) | – | no |
| Boyko, Popovych, Shapoval | $x'' - y = 0,\quad y'' = 0,\quad z'' = 0$ | 13 | (0, t<sup>2</sup>/2, -1, 0), (0, x/2, -y/2, 0), (t, 0, 2 y, 0) ... | – | no |
| Huang, Ivanova Table 3.7c | $-(u_{x} e^{u})_{x} + u_{tt}/x^{3} = 0$ | 4 | (2, t, 0), (1, 0, 1), (-x, 0, x) | (x, 0, -1), (x<sup>2</sup>, 0, x) | no |
| Huang, Ivanova Table 4.7e | $-(u_{x}/u)_{x} + u_{tt} e^{x} = 0$ | 4 | (-x, t, x), (1, -t/2, 0), (0, -t/2, 1) | (0, t, 2 u), (1, 0, -u), (x, t, -u x) | yes |
| Ndogmo (3.12a), p = 0 | $-y^{2} + y'' = 0$ | 2 | (x, 1) | – | yes |
| Ndogmo (3.12a), p = -15 | $-y^{2} + y'' + 15 y'/x = 0$ | 2 | (1, y/x), (x<sup>2</sup>, (3 x<sup>2</sup> y + 48)/x) | – | no |
| Ndogmo (v), A = 0, n = -3 | $y'' - 1/y^{3} = 0$ | 3 | (-2 x, 1), (-x<sup>2</sup>, x) | – | yes |
| Benney-Lin u<sub>t</sub> + u u<sub>x</sub> + u<sub>xxx</sub> + b (u<sub>xx</sub> + u<sub>xxxx</sub>) + α u_xxxxx = 0 | $α u_xxxxx + b (u_{xx} + u_{xxxx}) + u u_{x} + u_{t} + u_{xxx} = 0$ | 3 | (-t, 0, 1) | (t, 0, 1) | yes |
| Huang, Ivanova Table 1.5 | $-(u_{x} e^{u})_{x} + u_{tt} = 0$ | 4 | (-x, t, 0), (-x/2, 0, 1) | (x, 0, 2) | yes |
| Huang, Ivanova Table 1.10 | $-(u_{x}/u^{4})_{x} + u_{tt} = 0$ | 5 | (2 x, 0, 1), (0, -t<sup>2</sup>, t) | (0, 2 t, u), (2 x, 0, -u), (0, t<sup>2</sup>, t u) | yes |
| Stephani (13.5) | $2 a x y + x'' = 0,\quad a x^{2} + 6 a y^{2} + y'' = 0$ | 2 | (t/2, 1, 1/2) | (t, -2 x, -2 y) | yes |
| Stephani (7.63) | $y'' - y^{2}/x^{5} = 0$ | 2 | (1/5, 3/5), (x, x) | (-x<sup>2</sup>, -x y), (-x, -3 y) | no |
| Stephani (9.28) | $-y y'' + y'^{2} + y''' = 0$ | 2 | (-x, 1) | (x, -y) | yes |
| Steeb | $-2 u_{x} u_{y} + u_{xx} - u_{yy} = 0$ | 4 | (-x, y, 0) | (x, y, 0) | yes |
| Steeb: Landau-Ginzburg equation, a4 u<sup>5</sup> and further terms | $-a1 - a2 u - a3 u^{3} - a4 u^{5} + u_{t} + u_{xx} + u_{yy} + u_{zz} = 0$ | 7 | (y, x, 0, 0, 0), (0, -z, -y, 0, 0) | (y, -x, 0, 0, 0), (0, z, -y, 0, 0) | yes |
| Steeb | $-a1 - a2 u - a3 u^{3} + u_{t} + u_{xx} + u_{yy} + u_{zz} = 0$ | 7 | (y, x, 0, 0, 0), (0, -z, -y, 0, 0) | (y, -x, 0, 0, 0), (0, z, -y, 0, 0) | yes |
| Steeb: Landau-Ginzburg equation, a3 u<sup>3</sup> alone | $-a3 u^{3} + u_{t} + u_{xx} + u_{yy} + u_{zz} = 0$ | 8 | (-x/2, y/2, -z/2, t, 1/2), (y/2, x/2, 0, 0, 0), (0, -z/2, -y/2, 0, 0) | (y, -x, 0, 0, 0), (0, z, -y, 0, 0), (x, y, z, 2 t, -u) | no |
| Steeb: Landau-Ginzburg equation, a4 u<sup>5</sup> alone | $-a4 u^{5} + u_{t} + u_{xx} + u_{yy} + u_{zz} = 0$ | 8 | (-x/2, y/2, -z/2, t, 1/4), (y/2, x/2, 0, 0, 0), (0, -z/2, -y/2, 0, 0) | (y, -x, 0, 0, 0), (0, z, -y, 0, 0), (x, y, z, 2 t, -u/2) | no |
| Polyanin-Zaitsev 2.3.1.15 | $-A x/y^{7} + y'' = 0$ | 1 | (8/3, 1) | (x, 3 y/8) | yes |
| Polyanin-Zaitsev 2.3.1.16 | $-A x^{3}/y^{7} + y'' = 0$ | 1 | (8/5, 1) | (x, 5 y/8) | yes |
| Polyanin-Zaitsev 2.3.1.28 | $-A/(x^{2} y^{2}) + y'' = 0$ | 1 | (1, 0) | (x, 0) | yes |
| Polyanin-Zaitsev 2.3.1.27 | $-A x/y^{2} + y'' = 0$ | 1 | (1, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.3.1.19 | $-A y^{2}/x^{5} + y'' = 0$ | 2 | (1/5, 3/5), (x, x) | (x, 3 y), (x<sup>2</sup>, x y) | no |
| Polyanin-Zaitsev 2.5.2.79 | $-A x^{2} y'^{3}/y^{5} + y'' = 0$ | 2 | (3/5, 1/5), (y, y) | (x, y/3), (x y, y<sup>2</sup>) | no |
| Polyanin-Zaitsev 2.5.2.104 | $-A y'^{3}/(x^{2} y^{2}) + y'' = 0$ | 1 | (0, 1) | (0, y) | yes |
| Polyanin-Zaitsev 2.5.2.15 | $-A y'^{3}/(x y^{2}) + y'' = 0$ | 2 | (1, y), (0, 1) | (0, y), (x y, y<sup>2</sup>) | yes |
| Polyanin-Zaitsev 2.5.2.55 | $-A y'^{3}/x^{4} + y'' = 0$ | 2 | (1, 5 y/2) | (x, 5 y/2) | yes |
| Polyanin-Zaitsev 2.5.2.77 | $-A x^{2} y'^{3} + y'' = 0$ | 2 | (1, y) | (x, -y/2) | yes |
| Polyanin-Zaitsev 2.5.2.62 | $-A y y'^{3}/x^{7} + y'' = 0$ | 1 | (1, 8/3) | (x, 8 y/3) | yes |
| Polyanin-Zaitsev 2.5.2.57 | $-A y y'^{3}/x^{4} + y'' = 0$ | 2 | (1, 5/3), (y, y) | (x, 5 y/3), (x y, y<sup>2</sup>) | no |
| Polyanin-Zaitsev 2.5.2.102 | $-A y y'^{3}/x^{2} + y'' = 0$ | 1 | (1, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.5.2.63 | $-A y^{3} y'^{3}/x^{7} + y'' = 0$ | 1 | (1, 8/5) | (x, 8 y/5) | yes |
| Polyanin-Zaitsev 2.4.2.39 | $-A x^{4}/y^{7} - B x^{3}/y^{7} + y'' = 0$ | 1 | ((8 A x + 8 B)/(5 B), (8 A x + 5 B)/(5 B)) | (8 x (A x + B), y (8 A x + 5 B)) | yes |
| Polyanin-Zaitsev 2.4.2.16 | $-A x^{2}/y^{5} - B/y^{5} + y'' = 0$ | 1 | (1/A, 1) | (x<sup>2</sup> + B/A, x y) | yes |
| Polyanin-Zaitsev 2.4.2.18 | $-A/y^{3} - B x/y^{4} + y'' = 0$ | 1 | (1/3, 1) | (x<sup>2</sup>, x y) | yes |
| Polyanin-Zaitsev 2.4.2.28 | $-A/(x y^{2}) - B/(x^{2} y^{2}) + y'' = 0$ | 1 | ((A x + B)/A, 1) | (x (A x + B)/A, x y) | yes |
| Polyanin-Zaitsev 2.4.2.22 | $-A/x^{3} - B/(x^{2} y) + y'' = 0$ | 1 | (1, 1) | (x<sup>2</sup>, x y) | yes |
| Polyanin-Zaitsev 2.4.2.69 | $-A y^{2}/x^{5} - B/x^{3} + y'' = 0$ | 1 | (1/5, 1/5) | (x<sup>2</sup>, x y) | yes |
| Polyanin-Zaitsev 2.6.2.58 | $y'^{3} (-A/y^{3} - B x^{2}/y^{5}) + y'' = 0$ | 1 | (1/5, 1/5) | (x y, y<sup>2</sup>) | yes |
| Polyanin-Zaitsev 2.6.2.12 | $y'^{3} (-A/(x y^{2}) - B/y^{3}) + y'' = 0$ | 1 | (1, 1) | (x y, y<sup>2</sup>) | yes |
| Polyanin-Zaitsev 2.6.2.110 | $y'^{3} (-A/(x^{2} y) - B/(x^{2} y^{2})) + y'' = 0$ | 1 | (1, (A y + B)/A) | (A x y, y (A y + B)) | yes |
| Polyanin-Zaitsev 2.6.2.10 | $y'^{3} (-A y/x^{4} - B/x^{3}) + y'' = 0$ | 1 | (1, 1/3) | (x y, y<sup>2</sup>) | yes |
| Polyanin-Zaitsev 2.6.2.96 | $y'^{3} (-A y^{2}/x^{5} - B/x^{5}) + y'' = 0$ | 1 | (1, 1/A) | (A x y, A y<sup>2</sup> + B) | yes |
| Polyanin-Zaitsev 2.6.2.111 | $y'^{3} (-A y^{4}/x^{7} - B y^{3}/x^{7}) + y'' = 0$ | 1 | ((8 A y + 5 B)/(5 B), (8 A y + 8 B)/(5 B)) | (x (8 A y + 5 B)/8, y (A y + B)) | yes |
| Polyanin-Zaitsev 2.6.3.65 | $-2 A/(x y^{3}) - A/(x^{2} y^{2} y') + y'' = 0$ | 1 | (4, 1) | (4 x, y) | yes |
| Polyanin-Zaitsev 2.6.3.35 | $A x^{2}/y^{3} - A x/(y^{2} y') + y'' = 0$ | 1 | (1, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.48 | $A/x^{2} - A y/(x^{3} y') + y'' = 0$ | 1 | (1, 0) | (x, 0) | yes |
| Polyanin-Zaitsev 2.6.3.50 | $2 A/x - A y/(x^{2} y') + y'' = 0$ | 1 | (-1, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.33 | $A/x - A y/(x^{2} y') + y'' = 0$ | 1 | (-1, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.63 | $-A x^{2}/2 - A x y/y' + y'' = 0$ | 1 | (-1/4, 1) | (x/4, y) | yes |
| Polyanin-Zaitsev 2.6.3.21 | $A y y'/(2 x^{4}) - A y^{2}/x^{5} + y'' = 0$ | 1 | (1, 1/A) | (x/3, y) | yes |
| Polyanin-Zaitsev 2.6.3.17 | $-A x y y' - A y^{2} + y'' = 0$ | 1 | (1, 1/(3 x)) | (-x/2, y) | yes |
| Polyanin-Zaitsev 2.6.3.28 | $A x y'^{5/2}/y^{2} - A y'^{3/2}/y + y'' = 0$ | 1 | (-1/2, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.22 | $2 A x^{2} y'^{3}/y^{5} - A x y'^{2}/y^{4} + y'' = 0$ | 1 | (1/A, 1) | (3 x, y) | yes |
| Polyanin-Zaitsev 2.6.3.18 | $-A x^{2} y'^{3} - A x y y'^{2} + y'' = 0$ | 1 | (1/(3 y), 1) | (-2 x, y) | yes |
| Polyanin-Zaitsev 2.6.3.47 | $A x y'^{4}/y^{3} - A y'^{3}/y^{2} + y'' = 0$ | 1 | (0, 1) | (0, y) | yes |
| Polyanin-Zaitsev 2.6.3.66 | $-A y'^{4}/(2 x^{2} y^{2}) - A y'^{3}/(x^{3} y) + y'' = 0$ | 1 | (1/4, 1) | (x/4, y) | yes |
| Polyanin-Zaitsev 2.6.3.34 | $A x y'^{4}/y^{2} - A y'^{3}/y + y'' = 0$ | 1 | (1, -1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.49 | $A x y'^{4}/(2 y^{2}) - A y'^{3}/y + y'' = 0$ | 1 | (1, -1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.36 | $A y y'^{4}/x^{2} - A y^{2} y'^{3}/x^{3} + y'' = 0$ | 1 | (1, 1) | (x, y) | yes |
| Polyanin-Zaitsev 2.6.3.64 | $-2 A x y y'^{4} - A y^{2} y'^{3} + y'' = 0$ | 1 | (1, -1/4) | (4 x, y) | yes |
| Zwillinger Table 82.5 | $-C/y^{3} + y'' = 0$ | 3 | (-2 x, 1), (-x<sup>2</sup>, x) | (2 x, y), (x<sup>2</sup>, x y) | yes |
| Ibragimov-Meleshko-Suksern (4.11): travelling waves of the Boussinesq equation | $y'^{2} + y'' (c^{2} + y) + y'''' = 0$ | 2 | (x/2, c<sup>2</sup> + y) | (-x/2, c<sup>2</sup> + y) | yes |
| Ibragimov-Yasar (3.8) | $ρ u_{x} + ρ_{t} + ρ_{x} u = 0,\quad p_{x} + ρ (u u_{x} + u_{t}) = 0,\quad g p u_{x} + p_{t} + p_{x} u = 0$ | 6 | (-t, x, 0, 0, 0), (t, 0, u, 0, 2 ρ), (0, 0, 0, 1, ρ) | (t, x, 0, 0, 0), (t, 0, -u, 0, 2 ρ), (0, 0, 0, p, ρ) | no |

</details>

### Generators that depend on the parameters lost (126)

SPDE solves the determining equations for generic values of the parameters and loses the generators that depend on them: scalings whose exponents combine the parameters, factors like e<sup>-b m t</sup>.

<details><summary>The 126 entries</summary>


| entry | equation | dimension | result | note |
|---|---|---|---|---|
| Bluman-Kumei 4.138, K = e<sup>r atan(u)</sup>/(u<sup>2</sup> + 1) | $-u + v_{x} = 0,\quad -u_{x} e^{r \arctan(u)}/(u^{2} + 1) + v_{t} = 0$ | 5 | dimension 4 | Parameters: r. |
| Cherniha-Davydovych-King Table 1, case 5 | $-(u^{k} u_{x})_{x} - a1 u^{c + 1} e^{v} + u_{t} = 0,\quad a2 u^{c - k} e^{v} + v_{xx} = 0$ | 4 | dimension 3. Missing: (0, k t, -u, c - k) | Parameters: a1, a2, c, k. |
| Cherniha-Davydovych-King Table 1, case 6 | $-(u^{k} u_{x})_{x} - a1 u^{c + 1} v^{b} + u_{t} = 0,\quad a2 u^{c - k} v^{b + 1} + v_{xx} = 0$ | 4 | dimension 2. Missing: (b x, 2 b t, 0, -2 v), (0, b k t, -b u, v (c - k)) | Parameters: a1, a2, b, c, k. |
| Cherniha-Davydovych-King Table 1, case 7 | $-(u^{k} u_{x})_{x} - a1 u^{k + 1} - u v + u_{t} = 0,\quad a2 u^{k} + v_{xx} = 0$ | infinite | dimension 2. Missing: (0, -k t, u, k v), (0, -k t<sup>2</sup>, 2 t u, 2 k t v + 2) | Parameters: a1, a2, k. |
| Cherniha-Davydovych-King Table 2, case 5 | $-(u^{k} u_{x})_{x} - u v + u_{t} = 0,\quad v_{xx} = 0$ | infinite | dimension 3. Rejected: (x/2, -t, 0, 1). Missing: (k x, 0, 2 u, 0), (0, -k t, u, k v), (0, -k t<sup>2</sup>, 2 t u, 2 k t v + 2) | Parameters: k. |
| CRC 2, 13.4.1.1 | $-(ρ^{sig} ρ_{x})_{x} - F + m ρ_{t} = 0,\quad -F^{2} + F_{t} m ρ - F_{x} ρ^{sig} ρ_{x} = 0$ | 4 | dimension 3. Missing: (sig x, 0, 2 ρ, 2 F) | Parameters: m, sig. |
| CRC 2, 13.4.1.2 | $-(ρ^{sig} ρ_{x})_{x} - (ρ^{sig} ρ_{y})_{y} - F + m ρ_{t} = 0,\quad -F^{2} + F_{t} m ρ - ρ^{sig} (F_{x} ρ_{x} + F_{y} ρ_{y}) = 0$ | 6 | dimension 5. Missing: (sig x, sig y, 0, 2 ρ, 2 F) | Parameters: m, sig. |
| CRC 2, 13.4.1.3 | $-(ρ^{sig} ρ_{x})_{x} - (ρ^{sig} ρ_{y})_{y} - (ρ^{sig} ρ_{z})_{z} - F + m ρ_{t} = 0,\quad -F^{2} + F_{t} m ρ - ρ^{sig} (F_{x} ρ_{x} + F_{y} ρ_{y} + F_{z} ρ_{z}) = 0$ | 9 | dimension 8. Rejected: (x/2, -y/2, -z/2, t, 0, 1), (z/2, 0, x/2, 0, 0, 0), (y/2, x/2, 0, 0, 0, 0). Missing: (y, -x, 0, 0, 0, 0), (z, 0, -x, 0, 0, 0), (x, y, z, 2 t, 0, -2 F), (sig x, sig y, sig z, 0, 2 ρ, 2 F). Not closed | Parameters: m, sig. |
| CRC 2, 13.4.2 | $(m ρ)_{t} - (m^{sig} ρ_{x} ν(ρ))_{x} - F(φ) = 0,\quad m φ_{t} ρ - m^{sig} φ_{x} ρ_{x} ν(ρ) - Φ(φ) = 0,\quad m_{t} - φ = 0$ | 3 | dimension 2 | Parameters: sig. |
| CRC 2, 13.4.2 | $(m ρ)_{t} - (m^{sig} ρ^{a} ρ_{x})_{x} - φ^{gam} = 0,\quad m φ_{t} ρ - m^{sig} φ_{x} ρ^{a} ρ_{x} - φ^{gam + 1} = 0,\quad m_{t} - φ = 0$ | 4 | dimension 2. Missing: (sig x, 2 t, 0, 0, 2 m), (x (a gam - a + sig - 1), 0, ρ (2 gam - 2), 2 φ, 2 m) | Parameters: a, gam, sig. |
| CRC 2, 15.3.2: 1D viscous MHD | $(ρ v)_{x} + ρ_{t} = 0,\quad h h_{x}/(4 π ρ) + p_{x}/ρ + v v_{x} + v_{t} = 0,\quad (h v)_{x} - (h_{x} k/(p/ρ)^{m})_{x} + h_{t} = 0,\quad gam p v_{x} - h_{x}^{2} k (gam - 1)/(4 π (p/ρ)^{m}) + p_{t} + p_{x} v = 0$ | 5 | dimension 3. Rejected: (-t, 0, 1, 0, 0, 0). Missing: (t, 0, 1, 0, 0, 0), (0, 0, 0, ρ, p, h/2), (x, t (2 m + 2)/(2 m + 1), -v/(2 m + 1), 0, -2 p/(2 m + 1), -h/(2 m + 1)) | Parameters: gam, k, m. |
| EqWorld 1.4.2 | $a k (a^{2} + b^{2})^{n} + a_{xx} - b_{t} = 0,\quad a_{t} + b k (a^{2} + b^{2})^{n} + b_{xx} = 0$ | 5 | dimension 2 | Parameters: k, n. |
| Bluman-Kumei Exercise 3.3-4 | $2 (lam y' (kap + y)^{ν})' + x y' = 0$ | 1 | dimension 0 | Parameters: kap, lam, ν. |
| Bluman-Kumei Exercise 3.3-5 | $x y' - y + y'' e^{lam \arctan(y')}/(y'^{2} + 1) = 0$ | 1 | dimension 0 | Parameters: lam. |
| CRC 1, 10.3 | $v_{t} - v_{xx} e^{n \arctan(v_{x})}/(v_{x}^{2} + 1) = 0$ | 5 | dimension 4. Missing: (v, n t, -x) | Parameters: n. |
| CRC 1, 10.5 | $-(u^{σ} u_{x})_{x} - a u^{n} + u_{t} = 0$ | 3 | dimension 2. Missing: (x (n - σ - 1), t (2 n - 2), -2 u) | Parameters: a, n, σ. |
| CRC 1, 10.5 | $-(u^{σ} u_{x})_{x} - d u + u_{t} = 0$ | 4 | dimension 2. Missing: (σ x, 0, 2 u), (0, e<sup>-d σ t</sup>, d u e<sup>-d σ t</sup>) | Parameters: d, σ. |
| CRC 1, 10.11 | $-(lam u_{x} (μ + u)^{ν})_{x} + u_{t} + u_{tt} = 0$ | 3 | dimension 2. Missing: (ν x, 0, 2 μ + 2 u) | Parameters: lam, μ, ν. |
| CRC 1, 11.6 | $-(u^{2 m} u_{x})_{x} + u u_{x} + u_{t} = 0$ | 3 | dimension 2. Missing: (x (2 m - 1), t (2 m - 2), u) | Parameters: m. |
| CRC 1, 12.4 | $-(k u^{σ} u_{x})_{x} + u_{tt} = 0$ | 4 | dimension 3. Missing: (x, 0, 2 u/σ) | Parameters: k, σ. |
| CRC 1, 12.4 | $-(k u_{x}/u^{4/3})_{x} + u_{tt} = 0$ | 5 | dimension 3 | Parameters: k. |
| EqWorld 1.2.2 | $-(w^{m} w_{x})_{x} a - b w + w_{t} = 0$ | 4 | dimension 2. Missing: (m x, 0, 2 w), (0, e<sup>-b m t</sup>, b w e<sup>-b m t</sup>) | Parameters: a, b, m. |
| EqWorld 1.2.3 | $-(w^{m} w_{x})_{x} a - b w^{m + 1} + w_{t} = 0$ | 3 | dimension 2. Missing: (0, -m t, w) | Parameters: a, b, m. |
| EqWorld 1.2.4 | $-(w^{m} w_{x})_{x} a - b w^{1 - m} + w_{t} = 0$ | 3 | dimension 2. Missing: (m x, m t, w) | Parameters: a, b, m. |
| EqWorld 1.2.5 | $-(w^{2 n} w_{x})_{x} a - b w^{1 - n} + w_{t} = 0$ | 3 | dimension 2. Missing: (3 n x, 2 n t, 2 w) | Parameters: a, b, n. |
| EqWorld 2.2.2 | $-(w^{n} w_{x})_{x} a - b w^{k} + w_{tt} = 0$ | 3 | dimension 2. Missing: (x (-k + n + 1), t (1 - k), 2 w) | Parameters: a, b, k, n. |
| Cherniha, King, Kovalenko 10 | $-e_{2} u + u_{t} - u_{x}^{k} u_{xx} = 0$ | 5 | dimension 3 | Parameters: e<sub>2</sub>, k. |
| AIMS 2026 I-(1) | $-(u^{m} u_{x}^{n})_{x} - e u^{r} + u_{t} = 0$ | 3 | dimension 2 | Parameters: e, m, n, r. |
| AIMS 2026 I-(2) | $-(u^{m} u_{x}^{n})_{x} - e_{2} u^{m + n} + e_{3} u/(m + n - 1) + u_{t} = 0$ | 3 | dimension 2 | Parameters: e<sub>2</sub>, e<sub>3</sub>, m, n. |
| AIMS 2026 I-(4) | $-(u^{m} u_{x}^{n})_{x} - e_{2} u + u_{t} = 0$ | 4 | dimension 2. Missing: (x (m + n - 1)/(n + 1), 0, u), (0, e<sup>e<sub>2</sub> t (-m - n + 1)</sup>, e<sub>2</sub> u e<sup>e<sub>2</sub> t (-m - n + 1)</sup>) | Parameters: e<sub>2</sub>, m, n. |
| AIMS 2026 I-(5) | $-(u^{1 - n} u_{x}^{n})_{x} - e_{2} u + u_{t} = 0$ | 4 | dimension 2. Missing: (0, 0, u), (x, t (n + 1), e<sub>2</sub> t u (n + 1)) | Parameters: e<sub>2</sub>, n. |
| AIMS 2026 II-(1) | $-(u_{x}^{n} e^{u})_{x} - e_{2} e^{q u} + u_{t} = 0$ | 3 | dimension 2 | Parameters: e<sub>2</sub>, n, q. |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 7 | $-δ u_{x}^{2 p} u_{xx} e^{2 x} - ν u_{x}^{2 p + 1} e^{2 x} + u_{tt} = 0$ | 5 | dimension 4. Rejected: (1, t, 0). Missing: (p, 0, -u), (-1, t, 0) | Parameters: δ, ν, p. |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 15 | $-δ u_{x}^{2 p} u_{xx} - ε u_{x}^{p + 1/2} + u_{tt} - 2 x = 0$ | 5 | dimension 4. Rejected: (1, 0, -t<sup>2</sup>). Missing: (1, 0, t<sup>2</sup>), (x (2 p + 1), t, u (2 p + 3)) | Parameters: δ, ε, p. |
| Popovych, Ivanova 3.2 | $-(u^{μ} u_{x})_{x} - u^{ν} u_{x} + u_{t} = 0$ | 3 | dimension 2 | Parameters: μ, ν. |
| Popovych, Ivanova 3.3 | $-(u^{μ} u_{x})_{x} + u_{t} - u_{x} \log(u) = 0$ | 3 | dimension 2 | Parameters: μ. |
| Popovych, Ivanova 3.6d | $-(u_{x}/u)_{x} + u_{t} e^{g e^{-x} - 2 x} - u_{x}/u = 0$ | 4 | dimension 2 | Parameters: g. |
| Bollati, Borrego Rodriguez, Briozzo 4.3 | $-(u_{x} (bet u^{p} + 1))_{x} + α u_{t} (bet u^{p} + 1) = 0$ | infinite | dimension 5 | Parameters: α, bet, p. |
| Kamke 6.128 | $a y'^{2} + b y y' + c y^{2} + d y^{1 - a} + y y'' = 0$ | 8 | dimension 1 | Parameters: a, b, c, d. |
| EqWorld ODE 3.25 | $x y'' - y' (k + x^{k} f(y) - 1) = 0$ | 1 | dimension 0 | Parameters: k. |
| EqWorld ODE 3.36 | $a y^{4 n - 2} - n y'^{2} + y^{2} f(x) + y y'' = 0$ | 3 | dimension 0 | Parameters: a, n. |
| CRC 2, 8.16.1 (8.389) | $-c (u_{t}^{2} - u_{x}^{2} - u_{y}^{2})^{3/2} - u_{t}^{2} u_{tt} + 2 u_{t} u_{tx} u_{x} + 2 u_{t} u_{ty} u_{y} - u_{x}^{2} u_{xx} - 2 u_{x} u_{xy} u_{y} - u_{y}^{2} u_{yy} + (u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) (u_{tt} - u_{xx} - u_{yy}) = 0$ | infinite | dimension 4. Missing: (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0), (0, 0, 0, u<sup>2</sup>), (u, 0, 0, 0), (0, u<sup>2</sup>, 0, 0) | Parameters: c. |
| CRC 2, 8.16.1 (8.392) | $u_{tt} - u_{xx} - u_{yy} - (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy})/(u_{t}^{2} - u_{x}^{2} - u_{y}^{2} + 1) - (-3 k \sqrt{u_{t}^{2} - u_{x}^{2} - u_{y}^{2} + 1} - 3)/u = 0$ | 10 | dimension 4. Rejected: (t, x, y, 1). Missing: (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0), (t<sup>2</sup> - u<sup>2</sup> + x<sup>2</sup> + y<sup>2</sup>, 2 t x, 2 t y, 2 t u), (2 t x, t<sup>2</sup> + u<sup>2</sup> + x<sup>2</sup> - y<sup>2</sup>, 2 x y, 2 u x), (2 t y, 2 x y, t<sup>2</sup> + u<sup>2</sup> - x<sup>2</sup> + y<sup>2</sup>, 2 u y) | Parameters: k. |
| CRC 2, 8.16.1 (8.393) | $-c \sqrt{u_{t}^{2} - u_{x}^{2} - u_{y}^{2} + 1} + u_{tt} - u_{xx} - u_{yy} - (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy})/(u_{t}^{2} - u_{x}^{2} - u_{y}^{2} + 1) = 0$ | 10 | dimension 4. Missing: (0, y, -x, 0), (x, t, 0, 0), (y, 0, t, 0), (u, 0, 0, -t), (0, u, 0, x), (0, 0, u, y) | Parameters: c. |
| CRC 2, 9.3.1, glacier case 3 | $-(H^{2} (H ((A \log(x))_{x} + H_{x}))^{α})_{x} + H_{t} = 0$ | 2 | dimension 1. Missing: (x, t (α + 1), 0) | Parameters: A, α. |
| CRC 2, 9.3.1, glacier case 6 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} - C H^{2 α + 2} - H d/(2 α + 1) + H_{t} = 0$ | 3 | dimension 2. Missing: (0, e<sup>-d t</sup>/d, H e<sup>-d t</sup>/(2 α + 1)) | Parameters: C, α, d. |
| CRC 2, 9.3.1, glacier case 6, C = 0 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} - H d/(2 α + 1) + H_{t} = 0$ | 4 | dimension 2. Missing: (0, e<sup>-d t</sup>/d, H e<sup>-d t</sup>/(2 α + 1)), (x (2 α + 1), 0, H (α + 1)) | Parameters: α, d. |
| CRC 2, 9.3.1, glacier case 7 | $-(H^{2} (H ((0)_{x} + H_{x}))^{α})_{x} + H_{t} = 0$ | 4 | dimension 3. Rejected: (x, -α t, 1). Missing: (2 x, t, H), (x, t (α + 1), 0) | Parameters: α. |
| CRC 2, 9.7 | $(φ^{n} (1 - (φ_{t}/φ^{m})_{z}))_{z} + φ_{t} = 0$ | 3 | dimension 2 | Parameters: m, n. |
| CRC 3, 8.2.2, L3;7 | $-C (y'^{2} + 1)^{3/2} e^{b \arctan(y')} + y'' = 0$ | 3 | dimension 2. Missing: (b x + y, b y - x) | Parameters: C, b. |
| CRC 3, 8.3.3, L4;5 II | $-C (2 x y'' + y')^{3/2}/(x^{2} \sqrt{y'}) + y''' - 3 y''^{2}/y' = 0$ | 4 | dimension 1. Missing: (x, y), (2 x y, y<sup>2</sup>), (x, 0) | Parameters: C. |
| CRC 3, 9.2.1.4.1 | $-(u^{σ} u_{x})_{x} + ε u^{ν} u_{t} + u_{tt} = 0$ | 3 | dimension 2. Missing: (x (1 - σ/(2 ν)), t, -u/ν) | Parameters: ε, ν, σ. |
| CRC 3, 9.2.2.1.2 | $-(u^{σ} u_{x})_{x} - (u^{σ} u_{y})_{y} + ε u_{t} + u_{tt} = 0$ | 5 | dimension 4. Rejected: (0, y/2, -x, 0). Missing: (0, y, -x, 0), (0, x, y, 2 u/σ) | Parameters: ε, σ. |
| CRC 3, 9.2.2.2.1 | $-(u^{m} u_{y})_{y} + u_{tt} - u_{xx} = 0$ | 6 | dimension 5. Missing: (0, 0, y, 2 u/m) | Parameters: m. |
| CRC 3, 9.2.2.2.2 | $-(u^{m} u_{y})_{y} + ε u_{t} + u_{tt} - u_{xx} = 0$ | 4 | dimension 3. Missing: (0, 0, y, 2 u/m) | Parameters: ε, m. |
| CRC 3, 9.2.3.1.1 | $-(u^{σ} u_{x})_{x} - (u^{σ} u_{y})_{y} - (u^{σ} u_{z})_{z} + u_{tt} = 0$ | 9 | dimension 8. Rejected: (t, -x, -y, -z, 0). Missing: (t, x, y, z, 0), (0, σ x, σ y, σ z, 2 u) | Parameters: σ. |
| CRC 3, 9.2.3.1.2 | $-(u^{σ} u_{x})_{x} - (u^{σ} u_{y})_{y} - (u^{σ} u_{z})_{z} + ε u_{t} + u_{tt} = 0$ | 8 | dimension 7. Rejected: (0, y/2, x, 0, 0), (0, z/2, 0, x, 0). Missing: (0, y, -x, 0, 0), (0, z, 0, -x, 0), (0, σ x, σ y, σ z, 2 u) | Parameters: ε, σ. |
| CRC 3, 9.2.3.2.1 | $-(u^{ν} u_{x})_{x} - (u^{ν} u_{y})_{y} + u_{tt} - u_{zz} = 0$ | 8 | dimension 7. Missing: (0, x, y, 0, 2 u/ν) | Parameters: ν. |
| CRC 3, 9.2.3.2.1 | $-(u^{m} u_{z})_{z} + u_{tt} - u_{xx} - u_{yy} = 0$ | 9 | dimension 8. Rejected: (-t, -x, -y, z, 0). Missing: (t, x, y, z, 0), (0, 0, 0, z, 2 u/m) | Parameters: m. |
| CRC 3, 9.2.3.2.2 | $-(u^{ν} u_{x})_{x} - (u^{ν} u_{y})_{y} + ε u_{t} + u_{tt} - u_{zz} = 0$ | 6 | dimension 5. Rejected: (0, y/2, -x, 0, 0). Missing: (0, y, -x, 0, 0), (0, x, y, 0, 2 u/ν) | Parameters: ε, ν. |
| CRC 3, 9.2.3.2.2 | $-(u^{m} u_{z})_{z} + ε u_{t} + u_{tt} - u_{xx} - u_{yy} = 0$ | 6 | dimension 5. Missing: (0, 0, 0, z, 2 u/m) | Parameters: ε, m. |
| Abd-el-Malek, Amin, Table 1.4 | $(u^{n})_{x} α - (u^{n})_{xx} b + u_{t} = 0$ | 3 | dimension 2 | Parameters: α, b, n. |
| Abd-el-Malek, Amin, Table 3.1 | $(u^{2})_{x} α - b \sqrt{t} u_{xxx} + u_{t} + u_{xx} = 0$ | 3 | dimension 2 | Parameters: α, b. |
| Orhan (10) | $(c n y^{n - 1} y'/m^{2})' - c y^{n} = 0$ | 8 | dimension 1 | Parameters: c, m, n. |
| Huang, Li, Yu, Table 1.12 | $-(0)_{x} + (u^{m} u_{xxx})_{x} + u_{tt} = 0$ | 4 | dimension 3. Missing: (-m t/2, 0, u) | Parameters: m. |
| Huang, Li, Yu, Table 1.13 | $-(0)_{x} + (u^{m} u_{xxx})_{x} - f u^{g} + u_{tt} = 0$ | 3 | dimension 2. Missing: (t (1 - g)/2, x (-g + m + 1)/4, u) | Parameters: f, g, m. |
| Huang, Li, Yu, Table 1.14 | $-(d u^{n} u_{x})_{x} + (u^{m} u_{xxx})_{x} - f u^{-m + 2 n + 1} + u_{tt} = 0$ | 3 | dimension 2. Missing: (t (m - 2 n)/2, x (m - n)/2, u) | Parameters: d, f, m, n. |
| Marquez, Bruzon, case 5 | $-(((f1 + u)^{p})_{x} c_{1})_{x} - (b1 u_{tx})_{x} + u_{tt} = 0$ | 3 | dimension 2. Missing: (x, 2 t, (2 f1 + 2 u)/(1 - p)) | Parameters: b1, c<sub>1</sub>, f1, p. |
| Marquez, Bruzon, case 6 | $-(((f2 + u)^{p})_{x} c_{2} (c_{1} - x)^{n})_{x} - (b1 u_{tx})_{x} + u_{tt} = 0$ | 2 | dimension 1. Missing: (c<sub>1</sub> - x, -2 t, (f2 + u) (n + 2)/(p - 1)) | Parameters: b1, c<sub>1</sub>, c<sub>2</sub>, f2, n, p. |
| Marquez, Bruzon, case 7 | $-(((f1 + u)^{p})_{x} c_{2}/(b2 - x)^{m})_{x} - (b3 u_{tx} (b2 - x)^{n})_{x} + u_{tt} = 0$ | 2 | dimension 1 | Parameters: b2, b3, c<sub>2</sub>, f1, m, n, p. |
| Bruzon, Garrido, Recio (6) | $(f1 (a + u)^{m} + f2 u)_{x} + (g1 (a + u)^{n})_{xxx} + (h1 (a + u)^{q})_{xyy} + u_{t} = 0$ | 4 | dimension 3 | Parameters: a, f1, f2, g1, h1, m, n, q. |
| Marquez, Recio, Gandarias (2) | $-(a (c + u)^{p} - u_{xx})_{xx} + ν u_{t} = 0$ | 3 | dimension 2. Missing: (x, 4 t, (-2 c - 2 u)/(p - 1)) | Parameters: a, c, ν, p. |
| Gungor Example 3.8, E(2) | $-c y''^{3}/(y'^{2} + 1)^{3/2} - 3 y' y''^{2} + y''' (y'^{2} + 1) = 0$ | 3 | dimension 2. Missing: (-y, x) | Parameters: c. |
| Gungor Example 4.5, (85) | $y'' - (y'^{2} + 1) (c \sqrt{y'^{2} + 1} + 2 x y' - 2 y)/(x^{2} + y^{2} + 1) = 0$ | 3 | dimension 0 | Parameters: c. |
| Gungor Example 4.11, m = -15/7 | $-K y^{2}/x^{15/7} + y'' = 0$ | 2 | dimension 0 | Parameters: K. |
| Gungor Example 4.11, m = -20/7 | $-K y^{2}/x^{20/7} + y'' = 0$ | 2 | dimension 0 | Parameters: K. |
| Gandarias, Venero, Ramirez u<sub>t</sub> = (u<sup>n</sup>)<sub>xx</sub> + C/(x + lam) (u<sup>n</sup>)<sub>x</sub> | $-(u^{n})_{x} C/(lam + x) - (u^{n})_{xx} + u_{t} = 0$ | 3 | dimension 2. Missing: (0, -t, u/(n - 1)) | Parameters: C, lam, n. |
| Gandarias, Venero, Ramirez u<sub>t</sub> = (u<sup>n</sup>)<sub>xx</sub> + C/(x + lam) (u<sup>n</sup>)<sub>x</sub>, C = (3 n + 1)/(n + 1) | $-(u^{n})_{x} (3 n + 1)/((lam + x) (n + 1)) - (u^{n})_{xx} + u_{t} = 0$ | 4 | dimension 2. Missing: (0, -t, u/(n - 1)), ((lam + x)<sup>(1 - n)/(n + 1)</sup>, 0, -2 u/((lam + x)<sup>2 n/(n + 1)</sup> (n + 1))) | Parameters: lam, n. |
| Abuloha et al. L4;5 | $-α (u' + 2 u'' x)^{3/2}/(\sqrt{u'} x^{2}) + u''' - 3 u''^{2}/u' = 0$ | 4 | dimension 1. Missing: (x, u), (x, 0), (2 u x, u<sup>2</sup>) | Parameters: α. |
| Ozemir, Gungor (3.32) | $g1 t^{-a - 1} v (v^{2} + w^{2}) - g2 t^{-a - 1} w (v^{2} + w^{2}) + q1 t^{-2 a - 1} v (v^{2} + w^{2})^{2} - q2 t^{-2 a - 1} w (v^{2} + w^{2})^{2} + v_{xx} - w_{t} = 0,\quad g1 t^{-a - 1} w (v^{2} + w^{2}) + g2 t^{-a - 1} v (v^{2} + w^{2}) + q1 t^{-2 a - 1} w (v^{2} + w^{2})^{2} + q2 t^{-2 a - 1} v (v^{2} + w^{2})^{2} + v_{t} + w_{xx} = 0$ | 4 | dimension 3. Rejected: (t, 0, -w x/4, v x/4). Missing: (2 t, 0, -w x, v x), (x, 2 t, a v, a w) | Parameters: a, g1, g2, q1, q2. |
| Popovych, Ivanova, Eshraghi 2.7 | $u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} = 0,\quad u_{t} + v (u^{2} + v^{2})^{gam/2} + v_{xx} = 0$ | 5 | dimension 2 | Parameters: gam. |
| Popovych, Ivanova, Eshraghi 2.8 | $u x + u (u^{2} + v^{2})^{gam/2} + u_{xx} - v_{t} = 0,\quad u_{t} + v x + v (u^{2} + v^{2})^{gam/2} + v_{xx} = 0$ | 5 | dimension 1 | Parameters: gam. |
| Huang, Zhou Table 2.3 | $-(u_{x} e^{u})_{x} - u u_{x} e^{u}/x + u_{tt} x^{q - 2} = 0$ | 2 | dimension 1 | Parameters: q. |
| Huang, Zhou Table 3.8b | $-(u^{μ} u_{x})_{x} + u_{tt} x^{(-3 μ - 4)/(μ + 1)} = 0$ | 4 | dimension 2. Rejected: (1, -3 μ t/2 - t, 0). Missing: (0, μ t, -2 u), (x (-2 μ - 2), t (μ + 2), 0), (x<sup>2</sup> (μ + 1), 0, u x) | Parameters: μ. |
| Huang, Ivanova Table 2.2c | $-(u_{x} H(u))_{x} + u_{tt} (1 + e^{-x})^{lam} e^{-2 x} - u_{x} H(u) = 0$ | 2 | dimension 1 | Parameters: lam. |
| Huang, Ivanova Table 4.5 | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{tt} f(x) = 0$ | 2 | dimension 1 | Parameters: μ. |
| Huang, Ivanova Table 4.7b | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{tt} e^{-2 x} = 0$ | 4 | dimension 3 | Parameters: μ. |
| Huang, Ivanova Table 4.7c | $-(u^{μ} u_{x})_{x} + u_{tt} x^{(-3 μ - 4)/(μ + 1)} = 0$ | 4 | dimension 2. Rejected: (1, -3 μ t/2 - t, 0). Missing: (0, μ t, -2 u), (μ x (μ + 1), 0, u (-μ - 2)), (x<sup>2</sup> (μ + 1), 0, u x) | Parameters: μ. |
| Huang, Ivanova Table 4.7d | $-(u^{μ} u_{x})_{x} - u^{μ} u_{x} + u_{tt} (1 + e^{-x})^{(-3 μ - 4)/(μ + 1)} e^{-2 x} = 0$ | 4 | dimension 1 | Parameters: μ. |
| Cherniha, Broadbridge, Myroniuk 3 | $-(d u^{μ} u_{x})_{x} + (u^{ga} u_{xxx})_{x} - lam u^{-ga + 2 μ + 1} + u_{t} = 0$ | 3 | dimension 2. Missing: (x (ga - μ), t (2 ga - 4 μ), 2 u) | Parameters: d, ga, lam, μ. |
| Cherniha, Broadbridge, Myroniuk 6 | $(u^{ga} u_{xxx})_{x} + u_{t} = 0$ | 4 | dimension 3. Missing: (0, -2 ga t, 2 u) | Parameters: ga. |
| Huang, Yang, Zhou | $-(u^{m} u_xxxxx)_{x} + u_{t} = 0$ | 4 | dimension 3. Missing: (0, -t, u/m), (-x, 0, -6 u/m) | Parameters: m. |
| Huang, Ivanova Table 1.6 | $-(u^{μ} u_{x})_{x} - u^{ν} u_{x} + u_{tt} = 0$ | 3 | dimension 2. Missing: (x (2 μ - 2 ν), t (μ - 2 ν), 2 u) | Parameters: μ, ν. |
| Huang, Ivanova Table 1.7 | $-(u^{μ} u_{x})_{x} + u_{tt} - u_{x} = 0$ | 3 | dimension 2. Missing: (2 μ x, μ t, 2 u) | Parameters: μ. |
| Huang, Ivanova Table 1.8a | $-(u^{μ} u_{x})_{x} + u_{tt} = 0$ | 4 | dimension 3. Missing: (0, μ t, -2 u), (μ x, 0, 2 u) | Parameters: μ. |
| Polyanin-Zaitsev 2.3.1.21 | $-A y^{2}/x^{20/7} + y'' = 0$ | 2 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.3.1.20 | $-A y^{2}/x^{15/7} + y'' = 0$ | 2 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.5.2.95 | $-A y'^{11/5}/(x^{5/2} \sqrt{y}) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.5.2.64 | $-A y'^{7/3}/(\sqrt{x} y^{7/6}) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.5.2.36 | $-A y'^{5/2}/(\sqrt{x} y^{5/2}) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.5.2.85 | $-A x^{2} y'^{3}/y^{20/7} + y'' = 0$ | 2 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.5.2.82 | $-A x^{2} y'^{3}/y^{15/7} + y'' = 0$ | 2 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.4.2.71 | $-A y^{2}/x^{20/7} - B/x^{12/7} + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.4.2.70 | $-A y^{2}/x^{15/7} - B/x^{9/7} + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.4.2.74 | $-A y^{3}/x^{18/5} - B y^{2}/x^{14/5} + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.4.2.75 | $-A y^{3}/x^{12/5} - B y^{2}/x^{11/5} + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.6.2.112 | $y'^{3} (-A x^{2}/y^{14/5} - B x^{3}/y^{18/5}) + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.6.2.113 | $y'^{3} (-A x^{2}/y^{11/5} - B x^{3}/y^{12/5}) + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.6.2.60 | $y'^{3} (-A/y^{12/7} - B x^{2}/y^{20/7}) + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.6.2.59 | $y'^{3} (-A/y^{9/7} - B x^{2}/y^{15/7}) + y'' = 0$ | 1 | dimension 0 | Parameters: A, B. |
| Polyanin-Zaitsev 2.6.3.61 | $4 A \sqrt{x}/y^{3} - A/(\sqrt{x} y^{2} y') + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.59 | $5 A/(2 x^{2/5}) - A y/(x^{7/5} y') + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.55 | $-2 A y'/(\sqrt{x} y^{2}) - A/(x^{3/2} y) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.13 | $A \sqrt{x} y'/y^{2} - A/(\sqrt{x} y) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.53 | $A y'/(4 x^{2} \sqrt{y}) - A \sqrt{y}/x^{3} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.31 | $A y'/(\sqrt{x} \sqrt{y}) - A \sqrt{y}/x^{3/2} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.57 | $-A x y'/(2 \sqrt{y}) - A \sqrt{y} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.44 | $A x y'^{5/2}/(2 y^{3/2}) - A y'^{3/2}/\sqrt{y} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.20 | $-A x y'^{5/2} - A y y'^{3/2} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.54 | $4 A \sqrt{x} y'^{3}/y^{3} - A y'^{2}/(\sqrt{x} y^{2}) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.56 | $-A y'^{3}/(2 x y^{3/2}) - A y'^{2}/(x^{2} \sqrt{y}) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.32 | $A \sqrt{x} y'^{3}/y^{3/2} - A y'^{2}/(\sqrt{x} \sqrt{y}) + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.14 | $A y'^{3}/(x \sqrt{y}) - A \sqrt{y} y'^{2}/x^{2} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.58 | $-2 A \sqrt{x} y'^{3} - A y y'^{2}/\sqrt{x} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.62 | $A y'^{4}/(4 x^{2} \sqrt{y}) - A \sqrt{y} y'^{3}/x^{3} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |
| Polyanin-Zaitsev 2.6.3.60 | $2 A x y'^{4}/(5 y^{2/3}) - A y^{1/3} y'^{3} + y'' = 0$ | 1 | dimension 0 | Parameters: A. |

</details>

### Remaining conditions incomplete (46)

SPDE's remaining conditions are incomplete, so it reports more generators than there are (its wrong η components enter too).

<details><summary>The 46 entries</summary>


| entry | equation | dimension | result |
|---|---|---:|---|
| Kamke 1.535 | $8 x y'^{3} - 12 y y'^{2} + 9 y = 0$ | 3 | dimension infinite |
| Baumann p. 203 | $-a \sqrt{b^{2} u''^{2} + 1} + u'' u''' = 0$ | 3 | dimension 4 |
| Hydon Example 11.1 | $y'' - \tan(y') = 0$ | 2 | dimension 6 |
| CRC 1, 10.3 | $v_{t} - v_{xx} k(v_{x}) = 0$ | 4 | dimension 5 |
| CRC 1, 10.4 | $w_{xx} - G(w_{t}) = 0$ | 5 | dimension infinite |
| CRC 1, 10.10 | $τ0 u_{tt} + u_{t} - u_{xx} k(u_{x}) = 0$ | 4 | dimension 5 |
| CRC 1, 12.4 | $v_{tt} - v_{xx} φ(v_{x}) = 0$ | 5 | dimension 6 |
| CRC 1, 12.4 | $-k e^{w_{xx}} + w_{tt} = 0$ | 8 | dimension 11 |
| Gabel et al. 7 | $u_{t} - \arctan(u_{xx}) = 0$ | 5 | dimension infinite |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 13 | $-δ u_{xx} e^{2 u_{x}} + u_{tt} - e^{q u_{x}} = 0$ | 5 | dimension 6 |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 14 | $-δ u_{x}^{2 p} u_{xx} + u_{tt} - u_{x}^{q} = 0$ | 5 | dimension 6 |
| Bihlo, Dos Santos Cardoso-Bihlo, Popovych 16 | $-δ u_{x}^{2 p} u_{xx} + u_{tt} - 2 \log(u_{x}) = 0$ | 5 | dimension 6 |
| Kamke 1.518 | $y'^{3} - (-a + y)^{2} (-b + y)^{2} = 0$ | 3 | dimension infinite |
| Kamke 1.520 | $-y + y'^{3} + y' = 0$ | 1 | dimension infinite |
| Kamke 1.521 | $x y' - y + y'^{3} = 0$ | 3 | dimension infinite |
| Kamke 1.522 | $y + y'^{3} + y' (-x - 5) = 0$ | 3 | dimension infinite |
| Kamke 1.523 | $-a x y' + x^{3} + y'^{3} = 0$ | 1 | dimension infinite |
| Kamke 1.524 | $y^{2} - 2 y y' + y'^{3} = 0$ | 1 | dimension infinite |
| Kamke 1.526 | $-x^{3} y^{3} + y'^{3} - y'^{2} (x^{2} + x y + y^{2}) + y' (x^{3} y + x^{2} y^{2} + x y^{3}) = 0$ | 0 | dimension infinite |
| Kamke 1.527 | $-x y^{4} y' - y^{5} + y'^{3} = 0$ | 3 | dimension infinite |
| Kamke 1.528 | $a b x + a y'^{2} + b y + y'^{3} = 0$ | 1 | dimension infinite |
| Kamke 1.529 | $x y'^{2} - y + y'^{3} = 0$ | 0 | dimension infinite |
| Kamke 1.530 | $y^{2} - y y'^{2} + y'^{3} = 0$ | 1 | dimension infinite |
| Kamke 1.532 | $a y'^{3} + b y'^{2} + c y' - d - y = 0$ | 1 | dimension infinite |
| Kamke 1.533 | $a + x y'^{3} - y y'^{2} = 0$ | 3 | dimension infinite |
| Kamke 1.534 | $4 x y'^{3} - x - 6 y y'^{2} + 3 y = 0$ | 1 | dimension infinite |
| Kamke 1.536 | $b x y'^{2} (-a^{2} + x^{2}) + b x + y'^{3} (-a^{2} + x^{2}) + y' = 0$ | 1 | dimension infinite |
| Kamke 1.537 | $-2 x^{5} y + x^{3} y'^{3} - 3 x^{2} y y'^{2} - y^{3} + y' (x^{6} + 3 x y^{2}) = 0$ | 3 | dimension infinite |
| Kamke 1.538 | $-y y' + 2 (x y' + y)^{3} = 0$ | 1 | dimension infinite |
| Kamke 1.540 | $2 x y' - x + 2 y y'^{3} - y y'^{2} = 0$ | 1 | dimension infinite |
| Kamke 1.541 | $2 x y' + y^{2} y'^{3} - y = 0$ | 3 | dimension infinite |
| Kamke 1.542 | $2 x y' + 16 y^{2} y'^{3} - y = 0$ | 3 | dimension infinite |
| Kamke 1.543 | $-x^{2} y + x y^{2} y'^{3} + x y' (x^{2} + 1) - y^{3} y'^{2} = 0$ | 3 | dimension infinite |
| Kamke 1.544 | $x^{7} y^{2} y'^{3} + 3 x^{5} y^{4} y' - x^{4} y^{5} - y'^{2} (3 x^{6} y^{3} - 1) = 0$ | 3 | dimension infinite |
| Kamke 1.545 | $y'^{4} - (-a + y)^{3} (-b + y)^{2} = 0$ | 3 | dimension infinite |
| Kamke 1.546 | $3 x + y'^{4} + y'^{2} (3 x - 3) - y' (6 y - 3) = 0$ | 0 | dimension infinite |
| Kamke 1.547 | $-4 y (x y' - 2 y)^{2} + y'^{4} = 0$ | 1 | dimension infinite |
| Kamke 1.548 | $y'^{6} - (-a + y)^{4} (-b + y)^{3} = 0$ | 3 | dimension infinite |
| Kamke 1.549 | $-a^{2} + x^{2} (y'^{2} + 1)^{3} = 0$ | 1 | dimension infinite |
| CRC 2, 8.16.1 (8.387) | $a (u_{t}^{2} - u_{x}^{2} - u_{y}^{2}) (u_{tt} - u_{xx} - u_{yy}) + b (u_{t}^{2} u_{tt} - 2 u_{t} u_{tx} u_{x} - 2 u_{t} u_{ty} u_{y} + u_{x}^{2} u_{xx} + 2 u_{x} u_{xy} u_{y} + u_{y}^{2} u_{yy}) - c (u_{t}^{2} - u_{x}^{2} - u_{y}^{2})^{k + 2} = 0$ | 8 | dimension 9 |
| CRC 3, 8.2.2, L2;1 | $y'' - f(y') = 0$ | 2 | dimension 6 |
| CRC 3, 8.2.2, L2;2 | $x y'' - f(y') = 0$ | 2 | dimension 6 |
| CRC 3, 8.3.3, L2;1 I | $y''' - f(y', y'') = 0$ | 2 | dimension 4 |
| CRC 3, 8.3.3, L2;1 II | $y''' - f(x, y'') = 0$ | 2 | dimension 5 |
| CRC 3, 8.3.3, L3;2 | $y''' - f(y'') = 0$ | 3 | dimension 5 |
| Papamikos, Pryer (2.1) | $u_{xx}^{2} + 2 u_{xy}^{2} + u_{yy}^{2} - 1 = 0$ | 7 | dimension 8 |

</details>

### Generators lost (5)

SPDE's solution of the determining equations loses generators; not traced further.


| entry | equation | dimension | result |
|---|---|---:|---|
| Schwarz Example 5.35 | $-y'^{6} e^{-2/y'} + y'^{2} y''' - 3 y' y''^{2} - y''^{2} = 0$ | 3 | dimension 2 |
| Papamikos, Pryer (1.6): two-dimensional infinity-Polylaplacian | $(u_{xx}^{2} + 2 u_{xy}^{2} + u_{yy}^{2})_{x}^{2} u_{xx} + 2 (u_{xx}^{2} + 2 u_{xy}^{2} + u_{yy}^{2})_{x} (u_{xx}^{2} + 2 u_{xy}^{2} + u_{yy}^{2})_{y} u_{xy} + (u_{xx}^{2} + 2 u_{xy}^{2} + u_{yy}^{2})_{y}^{2} u_{yy} = 0$ | 8 | dimension 7. Missing: (x, y, 0), (0, 0, u) |
| Huang, Ivanova Table 4.7f | $-(u_{x}/u)_{x} + u_{tt} e^{-2 x + e^{-x}} - u_{x}/u = 0$ | 4 | dimension 2 |
| Huang, Ivanova Table 4.10c | $-(u_{x}/u^{4})_{x} + u_{tt}/x^{8/3} = 0$ | 5 | dimension 3 |
| Huang, Ivanova Table 1.11 | $-(u_{x}/u^{4/3})_{x} + u_{tt} = 0$ | 5 | dimension 3 |

### Non-polynomial function of a derivative (2)

SPDE splits the determining equations only by polynomial dependence on the derivatives; with F(w<sub>xx</sub>) or e<sup>3 atan(u<sub>x</sub>)</sup> its conditions are wrong.


| entry | equation | dimension | result |
|---|---|---:|---|
| CRC 1, 12.4 | $w_{tt} - F(w_{xx}) = 0$ | 7 | dimension 0 |
| Gabel et al. 6 | $u_{t} - u_{xx} e^{3 \arctan(u_{x})}/(u_{x}^{2} + 1) = 0$ | 5 | dimension 4. Missing: (u, 3 t, -x) |
