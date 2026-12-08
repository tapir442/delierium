# SymPy: the entries that differ

Part of [BENCHMARK.md](../../BENCHMARK.md#sympy), which explains the comparison; each entry with the equation, the dimension of its symmetry algebra (delierium's, the catalogue's) and what the tool returned.

## Entries that differ (39)

### One branch of y' (26)

The ODE is of degree ≥ 2 in y'; SymPy solves it for y' and uses one root, so its generators are symmetries of one branch only, not of the equation (sympy/sympy#30643). delierium works with the equation as given.

<details><summary>The 26 entries</summary>


[^zoo]: SymPy's ComplexInfinity: a division by zero inside its heuristics.

| entry | equation | generators | rejected |
|---|---|---:|---|
| Kamke 1.374 | $-y^{2} + y'^{2} - 2 y' = 0$ | 2 | (0, √(y<sup>2</sup> + 1) - 1) |
| Kamke 1.375 | $a y' + b x + y'^{2} = 0$ | 3 | (e<sup>-b Piecewise((log(a + √(a<sup>2</sup> - 4 b x))/b, Ne(b, 0)), (x/((-a/2 - √(a<sup>2</sup>)/2) √(a<sup>2</sup>)), True))</sup>, 0) |
| Kamke 1.376 | $a y' + b y + y'^{2} = 0$ | 2 | (0, e<sup>b Piecewise((log(a + √(a<sup>2</sup> - 4 b y))/b, Ne(b, 0)), (y/((-a/2 - √(a<sup>2</sup>)/2) √(a<sup>2</sup>)), True))</sup>) |
| Kamke 1.382 | $a x y' - b x^{2} - c + y'^{2} = 0$ | 2 | (1/(a x + √(a<sup>2</sup> x<sup>2</sup> + 4 b x<sup>2</sup> + 4 c)), 0) |
| Kamke 1.389 | $y (4 y + 1) + y'^{2} - y' (4 y + 1) = 0$ | 2 | (0, -4 y + √(4 y + 1) - 1) |
| Kamke 1.391 | $a b x y + y'^{2} + y' (a y + b x) = 0$ | 3 | (0, e<sup>-a x</sup>), (0, y), (1, 0) |
| Kamke 1.393 | $-y^{2} + 2 y y' \cot(x) + y'^{2} = 0$ | 3 | (0, e<sup>Integral(√(sin(x)<sup>-2</sup>) - cot(x), x)</sup>), (1/(√(sin(x)<sup>-2</sup>) - cot(x)), 0) |
| Kamke 1.396 | $-x y^{3} + y y' (-x + y) + y'^{2} = 0$ | 4 | (0, e<sup>x<sup>2</sup>/2</sup>), (0, y), (1/x, 0) ... |
| Kamke 1.403 | $a y'^{2} + b y' - y = 0$ | 2 | (0, e<sup>-2 a Piecewise((-log(b + √(4 a y + b<sup>2</sup>))/(2 a), Ne(a, 0)), (y/((-b - √(b<sup>2</sup>)) √(b<sup>2</sup>)), True))</sup>) |
| Kamke 1.431 | $x^{2} y'^{2} - y^{4} + y^{2} = 0$ | 2 | (e<sup>-Piecewise((I acosh(1/y), 1/Abs(y<sup>2</sup>) > 1), (-asin(1/y), True))</sup>, 0) |
| Kamke 1.438 | $x^{2} y'^{2} + 3 x y y' + 2 y^{2} = 0$ | 6 | (0, x<sup>-2</sup>), (1/√y, 0), (x, zoo[^zoo]/x) ... |
| Kamke 1.439 | $x^{2} y'^{2} + 3 x y y' + 3 y^{2} = 0$ | 6 | (0, e<sup>(-3/2 + √3 I/2) log(x)</sup>), (e<sup>-2 I log(y)/(√3 + 3 I)</sup>, 0), (x, zoo[^zoo]/x) ... |
| Kamke 1.440 | $x^{2} y'^{2} + 4 x y y' - 5 y^{2} = 0$ | 6 | (0, x<sup>-5</sup>), (y<sup>-1/5</sup>, 0), (x, zoo[^zoo]/x) ... |
| Kamke 1.441 | $x^{2} y'^{2} - 4 x y' (y + 2) + y (4 y + 8) = 0$ | 3 | (0, 2 y - 2 √(2 y + 4) + 4), (√(√(2 y + 4) - 2) √(2 y - 2 √(2 y + 4) + 4)/(2 y + 4)<sup>1/4</sup>, 0) |
| Kamke 1.442 | $x^{2} y'^{2} + y' (x^{3} + x^{2} y - 2 x y) + (1 - x) (-x^{2} y + y^{2}) = 0$ | 4 | (0, x e<sup>-x</sup>), (0, y), (nan, nan) ... |
| Kamke 1.445 | $a b y^{3} + x^{2} y'^{2} + y' (a x^{2} y^{3} + b) = 0$ | 2 | (0, y<sup>3</sup>), (1, 0) |
| Kamke 1.449 | $2 x y y' + y^{2} + y'^{2} (-a^{2} + x^{2}) = 0$ | 6 | (0, 1/(-a + x)), (-a + x, 0), (zoo[^zoo]/y, y) ... |
| Kamke 1.471 | $-x + y y'^{2} - y' (-x + y) = 0$ | 2 | (0, 1), (1, 0) |
| Kamke 1.481 | $x y y'^{2} + x y + y' (x^{2} + y^{2}) = 0$ | 6 | (0, 1/x), (0, y), (x, 0) ... |
| Kamke 1.505 | $-x^{3} + x y^{2} y'^{2} + 2 x y^{2} - 2 y^{3} y' = 0$ | 3 | (0, 1/y), (1/x, 0), (x + y, x + y) |
| Kamke 1.523 | $-a x y' + x^{3} + y'^{3} = 0$ | 3 | (e<sup>(-18 3<sup>1/3</sup> a (√3 √(27 - 4 a<sup>3</sup>) + 9)<sup>1/3</sup> - 9 2<sup>1/3</sup> √3 √(27 - 4 a<sup>3</sup>) - 81 2<sup>1/3</sup>) log(x)/(18 3<sup>1/3</sup> a (√3 √(27 - 4 a<sup>3</sup>) + 9)<sup>1/3</sup> + 9 2<sup>1/3</sup> √3 √(27 - 4 a<sup>3</sup>) + 81 2<sup>1/3</sup>)</sup>, 0), (x/2 - 3 2<sup>2/3</sup> (√3 √(27 - 4 a<sup>3</sup>) + 9)<sup>2/3</sup>/(2 3<sup>2/3</sup> a (√3 √(27 - 4 a<sup>3</sup>) + 9)<sup>1/3</sup> + 2<sup>1/3</sup> 3<sup>5/6</sup> √(27 - 4 a<sup>3</sup>) + 9 6<sup>1/3</sup>), x + y + 1) |
| Kamke 1.525 | $-a x y y' + 2 a y^{2} + y'^{2} = 0$ | 3 | (0, e<sup>a x<sup>2</sup>/4 - Piecewise((-4 a Piecewise((log(2 a<sup>2</sup> x + 2 √(a<sup>2</sup> x<sup>2</sup> - 8 a) √(a<sup>2</sup>))/√(a<sup>2</sup>), Ne(a, 0)), (x log(x)/√(a<sup>2</sup> x<sup>2</sup>), True)) + x √(a<sup>2</sup> x<sup>2</sup> - 8 a)/2, Ne(a<sup>2</sup>, 0)), (2 √2 x √(-a), True))/2</sup>), (1/(a x - √(a (a x<sup>2</sup> - 8))), 0), (nan, nan) |
| Kamke 1.536 | $b x y'^{2} (-a^{2} + x^{2}) + b x + y'^{3} (-a^{2} + x^{2}) + y' = 0$ | 2 | (√(-a<sup>2</sup> + x<sup>2</sup>), 0) |
| Kamke 1.539 | $y \sin(x) + y'^{3} \sin(x) + y'^{2} (-y \sin(x) + \cos(x)^{2}) - y' (y \cos(x)^{2} + \sin(x)) = 0$ | 2 | (0, 1), (sin(x), 0) |
| Kamke 1.540 | $2 x y' - x + 2 y y'^{3} - y y'^{2} = 0$ | 3 | (0, 1), (1, 0), (5 x/2 + y + 1, x + y + 1) |
| Kamke 1.549 | $-a^{2} + x^{2} (y'^{2} + 1)^{3} = 0$ | 2 | (1/√((a<sup>2</sup>/x<sup>2</sup>)<sup>1/3</sup> - 1), 0) |

</details>

### Generator fails the symmetry condition (11)

SymPy's heuristic returns a generator that fails the textbook condition η<sub>x</sub> + (η<sub>y</sub> - ξ<sub>x</sub>) F - ξ<sub>y</sub> F<sup>2</sup> - ξ F<sub>x</sub> - η F<sub>y</sub> = 0 for y' = F, checked independently of delierium.


| entry | equation | generators | rejected | note |
|---|---|---:|---|---|
| Kamke 1.38 | $-a y^{3} - b/x^{1.5} + y' = 0$ | 1 | (0, a y<sup>3</sup>/b + x<sup>-1.5</sup>) | – |
| Kamke 1.52 | $-a y^{n} - b x^{n/(1 - n)} + y' = 0$ | 2 | (0, Piecewise(((-1 + 1/n)/x<sup>n/(n - 1)</sup>, Ne(n, 0)), (log(x), True)) + Piecewise((-a y<sup>n</sup> (n - 1)/(b n), (n > 0) \| (n < 0)), (-a y<sup>n</sup>/b + a y<sup>n</sup>/(b n) - log(y) - 1/y<sup>n/(n - 1)</sup> + 1/(n y<sup>n/(n - 1)</sup>), True))) | – |
| Kamke 1.81 | $y' + 2 \tan(x) \tan(y) - 1 = 0$ | 1 | (0, 2 tan(y) - 1/tan(x)) | – |
| Kamke 1.188 | $-a y^{3} - b x^{3 n} + x^{2 n + 1} y' = 0$ | 2 | (0, Piecewise((x<sup>3 n</sup>/(3 n), Ne(n, 0)), (log(x), True)) + Piecewise((a y<sup>3</sup>/(3 b n), (n > 0) \| (n < 0)), (a y<sup>3</sup>/(3 b n) - log(y) + y<sup>3 n</sup>/(3 n), True))) | – |
| Kamke 1.189 | $-a y^{n} - b x^{n (m + 1)} + x^{m (n - 1) + n} y' = 0$ | 2 | (0, Piecewise(((a y<sup>n</sup> - b n (m + 1) log(y) + b y<sup>n (m + 1)</sup>)/(b n (m + 1)), Eq(m, -1) \| Eq(n, 0)), (a y<sup>n</sup>/(b n (m + 1)), True)) + Piecewise((log(x), Eq(m, -1) \| Eq(n, 0)), (x<sup>n (m + 1)</sup>/(n (m + 1)), True))) | – |
| Kamke 1.202 | $y' f(x) + g(x) tg(y) + h(x) = 0$ | 1 | (0, -tg(y) + Integral((g'(x) h(x) - h'(x) g(x))/g(x)<sup>2</sup>, x) - Integral((g'(y) h(y) - h'(y) g(y))/g(y)<sup>2</sup>, y) - h(y)/g(y)) | SymPy's generator has g(y), h(y) where the equation has g(x), h(x) (its integral in y of an expression in x). |
| Kamke 1.204 | $a y + x + y y' = 0$ | 3 | (0, 1/x + 1/(a y)) | – |
| Kamke 1.206 | $a y - 2 a + b e^{x} + y y' = 0$ | 1 | (0, -1/(-2 a + b e<sup>x</sup>) + (-2 a + b e<sup>y</sup>)/(a y (2 a - b e<sup>y</sup>))) | – |
| Kamke 1.213 | $-x - y + y' (y + 1) = 0$ | 2 | (0, (1 - y)/((y - 1) (y + 1)) - 1/(x - 1)) | – |
| Kamke 1.237 | $b y + c x + x y' (a + y) = 0$ | 2 | (0, -1/(-a b + c x) + (-a b + c y)/(b (a<sup>2</sup> b + a b y - a c y - c y<sup>2</sup>))) | – |
| Kamke 1.640 | $-y/(-\log(x) + \log(\log(y)) + 1) + y' = 0$ | 1 | (-log(x) + log(log(y)) + 1, 0) | – |

### nan as generator (2)

SymPy's heuristic returns (nan, nan).


| entry | equation | generators | rejected |
|---|---|---:|---|
| Kamke 1.161 | $x^{2} + 3 x y - 8 y + y' (x^{2} - 5 x + 6) = 0$ | 3 | (nan, nan) |
| Kamke 1.193 | $-a x (\log(x) + 1) + x y' \log(x) + y = 0$ | 3 | (nan, nan) |
