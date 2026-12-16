# DIMSYM (REDUCE): the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#dimsym-reduce), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Entries that differ (19)

### Same span, not recognized by delierium (8)

DIMSYM gives e<sup>b x</sup> and e<sup>-b x</sup>, the source cosh(b x) and sinh(b x): the same span, but delierium's span check (LieAlgebra._coordinates_of) does not rewrite the hyperbolic functions as exponentials (#202).


| entry | equation | dimension | result |
|---|---|---:|---|
| Lahno, Zhdanov, Magda I.1 | $b^{2} u \log(u) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u cosh(b x)), (0, 0, u sinh(b x)) |
| Lahno, Zhdanov, Magda I.2 | $-b^{2} u \log(u) + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u cos(b x)), (0, 0, u sin(b x)) |
| Lahno, Zhdanov, Magda III.3 | $-b^{2} u \log(u) - k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u cos(b x)), (0, 0, u sin(b x)) |
| Lahno, Zhdanov, Magda III.4 | $b^{2} u \log(u) - k t u + u_{tt} - u_{xx} + u_{x}^{2}/u = 0$ | 4 | (0, 0, u cosh(b x)), (0, 0, u sinh(b x)) |
| CRC 2, 9.8, soil water II.1, C = 0, B = A<sup>2</sup>/4 | $-(u_{x} e^{u})_{x} - (u_{z} e^{u})_{z} - A^{2} e^{u}/4 - A u_{z} e^{u} + u_{t} = 0$ | 6 | (0, e<sup>-A z/4</sup> sin(A x/4), -e<sup>-A z/4</sup> cos(A x/4), A e<sup>-A z/4</sup> cos(A x/4)/2), (0, e<sup>-A z/4</sup> cos(A x/4), e<sup>-A z/4</sup> sin(A x/4), -A e<sup>-A z/4</sup> sin(A x/4)/2). Not closed |
| Gandarias, Venero, Ramirez u<sub>t</sub> = (u<sup>n</sup>)<sub>xx</sub> + C/(x + lam) (u<sup>n</sup>)<sub>x</sub>, C = (3 n + 1)/(n + 1) | $-(u^{n})_{x} (3 n + 1)/((lam + x) (n + 1)) - (u^{n})_{xx} + u_{t} = 0$ | 4 | ((lam + x)<sup>(1 - n)/(n + 1)</sup>, 0, -2 u/((lam + x)<sup>2 n/(n + 1)</sup> (n + 1))) |
| Polyanin-Zaitsev 2.6.1.2 | $-A x^{n + 1} y^{m} + x y'' - y' (-m - n - 3)/(m + 1) = 0$ | 2 | (x<sup>(m - n - 1)/(m + 1)</sup>, x<sup>(-n - 2)/(m + 1)</sup> y (-n - 2)/(m + 1)) |
| Ibragimov-Wessels-Ellis (2.1) | $ω^{2} q + q'' = 0,\quad -Q ω^{2} + Q'' = 0$ | 7 | (0, cos(ω r), 0), (0, sin(ω r), 0), (0, 0, e<sup>ω r</sup>), (0, 0, e<sup>-ω r</sup>) |

### Not traced (5)

| entry | equation | dimension | result |
|---|---|---:|---|
| Bluman-Reid | $2 (u' K(u))' + u' x = 0$ | 0 | dimension 2 |
| Huang, Ivanova Table 3.7d | $-(u_{x} e^{u})_{x} + u_{tt} e^{-2 x}/(1 + e^{-x})^{3} - u_{x} e^{u} = 0$ | 4 | dimension 3. Missing: ((1 + e<sup>-x</sup>)<sup>2</sup> e<sup>x</sup>, 0, -1 - e<sup>-x</sup>) |
| Stephani (8.11) | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 1. Missing: (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |
| Polyanin-Zaitsev 2.6.1.42 | $-A x^{n + 1}/y^{4} + x y'' - y' (n/3 - 1/3) = 0$ | 2 | dimension 1. Missing: (x<sup>n/3 + 5/3</sup>, x<sup>n/3 + 2/3</sup> y (n/3 + 2/3)) |
| Polyanin-Zaitsev 2.6.1.37 | $-A x^{n + 1}/y^{5/2} + x y'' - y' (2 n/3 + 1/3) = 0$ | 2 | dimension 1. Missing: (x<sup>2 n/3 + 7/3</sup>, x<sup>2 n/3 + 4/3</sup> y (2 n/3 + 4/3)) |

### Trigonometric functions of the dependent variables (3)

sin, cos or cot of a dependent variable in the equation; DIMSYM splits the determining equations by them as independent functions (without sin<sup>2</sup> + cos<sup>2</sup> = 1) and loses the rotations.


| entry | equation | dimension | result |
|---|---|---:|---|
| CRC 2, 18.1 case 1.4 | $-J ph_{t} th_{t} \sin(2 th) - J ph_{tt} \sin(th)^{2} - b ph_{t} \sin(th)^{2} + ph_{x} th_{x} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th) + ph_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(th)^{2} = 0,\quad J ph_{t}^{2} \sin(2 th)/2 - J th_{tt} - b th_{t} - ph_{x}^{2} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) = 0$ | 5 | dimension 3. Missing: (0, 0, cos(ph), -sin(ph) cos(th)/sin(th)), (0, 0, sin(ph), cos(ph) cos(th)/sin(th)) |
| CRC 2, 18.1 case 2.3 | $-b ph_{t} \sin(th)^{2} + ph_{x} th_{x} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th) + ph_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(th)^{2} = 0,\quad -b th_{t} - ph_{x}^{2} (k \sin(th)^{2} + k \cos(th)^{2}) \sin(2 th)/2 + th_{xx} (k \sin(th)^{2} + k \cos(th)^{2}) = 0$ | 6 | dimension 4. Missing: (0, 0, cos(ph), -sin(ph) cos(th)/sin(th)), (0, 0, sin(ph), cos(ph) cos(th)/sin(th)) |
| Gungor Example 4.5, sphere | $-ν (y'^{2}/\sin(y)^{2} + 1)^{3/2} \sin(y)^{2} - 2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 3 | dimension 1. Missing: (cos(x) cot(y), sin(x)), (-sin(x) cot(y), cos(x)) |

### Trigonometric functions taken as independent (1)

The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). DIMSYM splits the determining equations by them as independent functions (DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without cot = cos/sin and sin<sup>2</sup> + cos<sup>2</sup> = 1, so its conditions are too strong; the equation is linearizable, dimension 8.


| entry | equation | dimension | result |
|---|---|---:|---|
| Bluman-Anco Exercise 3.5-3 | $-2 y'^{2} \cot(y) + y'' - \sin(y) \cos(y) = 0$ | 8 | dimension 1 |

### Determining equations left unsolved (1)

With the symbolic power y<sup>n</sup> DIMSYM stops with four determining equations unsolved (its log: 'integrals left in'); the dimension of what it returns is 6, the equation is linearizable, dimension 8.


| entry | equation | dimension | result |
|---|---|---:|---|
| Orhan (10) | $(c n y^{n - 1} y'/m^{2})' - c y^{n} = 0$ | 8 | dimension 6 |

### abs() in DIMSYM's own solution (1)

DIMSYM solves the determining equations with e<sup>abs(s) y</sup> (its log: 'found special function: e<sup>abs(p4)*x(3)</sup>'), then requires e<sup>4 abs(s) y</sup> and 1 to be linearly independent and loses the two generators e<sup>+-2 s y</sup> (d/dy -+ 3 s (u + a) d/du).


| entry | equation | dimension | result |
|---|---|---:|---|
| Bruzon, Garrido, Recio (6) | $(f2 u - h1 s^{2}/(a + u)^{1/3})_{x} + (g1 u)_{xxx} + (h1/(a + u)^{1/3})_{xyy} + u_{t} = 0$ | 6 | dimension 4. Missing: (0, 0, e<sup>2 s y</sup>, -3 s (a + u) e<sup>2 s y</sup>), (0, 0, e<sup>-2 s y</sup>, 3 s (a + u) e<sup>-2 s y</sup>) |
