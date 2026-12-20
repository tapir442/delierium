# Polyanin-Zaitsev integrate_ode run (#216)

```
start: 2026-12-07T17:27:46+01:00
CPU(s):                                  24
Model name:                              AMD Ryzen 9 7900X 12-Core Processor
CPU(s) scaling MHz:                      64%
               total        used        free      shared  buff/cache   available
Mem:            29Gi        18Gi       4.1Gi       519Mi       7.0Gi        11Gi
Linux 7.0.0-44-generic
3.14.7 sympy 1.14.0 delierium 2.12.0
be518bf Merge pull request #215 from tapir442/catalogue-194
run: 3 processes, nice 19, 4 GiB per child, timeout 20 s
run conditions from 2026-12-07 evening: 1 process (PZ_PROCESSES=1), nice 19, ionice idle, CPUQuota=50%, MemoryMax=6G, timeout 60 s, branch rebased on main 346941a
run conditions from 2026-12-08 07:37: 2 processes (PZ_PROCESSES=2), nice 19, ionice idle, CPUQuota=200%, MemoryMax=8G, timeout 20 s, from entry 1503 on
rerun 2026-12-09 (#218): the 309 Riccati equations of chapter 1 only, 3 processes, nice 19, MemoryMax=13G, timeout 60 s, branch pz-218 on main 909e05c
rerun 2026-12-10 (#218): the 253 Abel equations (1.3, 1.4.1) and 6 Abel equations of other sections, 3 processes, nice 19, MemoryMax=5G, timeout 20 s, branch pz-abel-218 on main 6456fb3; only verified and unverified results merged
rerun 2026-12-10 (#218): the 57 generalized Emden-Fowler equations with a chain of discrete transformations, 3 processes, nice 19, MemoryMax=5G, timeout 60 s, branch pz-discrete-218 on main d716ccd; only verified and unverified results merged
rerun 2026-12-10 (#218): the 906 linear equations of second order (2.1), 1 process (PZ_PROCESSES=1) from entry 391 on (3 before), nice 19, MemoryMax=5G, timeout 20 s, branch pz-linear-218 on main 008ebe5; only verified and unverified results merged
rerun 2026-12-10 (#218): the 1029 unsolved linear equations of order 3 and higher, 1 process (PZ_PROCESSES=1), nice 19, MemoryMax=5G, timeout 20 s, branch pz-linear3-218 on main 5d1f2ad; only verified and unverified results merged
rerun 2026-12-10 (#218): the 123 errors, crashes and memory failures, 1 process (PZ_PROCESSES=1), nice 19, MemoryMax=5G, timeout 20 s, main 019fa85; results other than errors merged
rerun 2026-12-10 (#218): the 380 unsolved first-order equations of Abel form (1.3, 1.4 and others), table of solvable Abel equations, 1 process (PZ_PROCESSES=1), nice 19, MemoryMax=5G, timeout 20 s; only verified and unverified results merged
rerun 2026-12-11 (#218): the 500 unsolved linear equations of 2.1 and the 562 unsolved (not timed out) linear equations of order >= 3, Bessel and Whittaker solutions, 1 process (PZ_PROCESSES=1), nice 19, MemoryMax=5G, CPUQuota=100%, timeout 20 s; only verified and unverified results merged
rerun 2026-12-11 (#218): the 396 still unsolved linear equations of 2.1 and 429 of order >= 3, Gauss hypergeometric solutions, 1 process, nice 19, MemoryMax=5G, CPUQuota=100%, timeout 20 s; only verified and unverified results merged
```
rerun 2026-12-17 (#218): the 814 linear equations with trigonometric or hyperbolic functions, change of the independent variable, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-trig-218 on main 17953a4; only changes to verified or unverified merged
rerun 2026-12-17 (#218): the 263 Abel equations of chapter 1 (first and second kind), particular solutions of the first kind and shifted table matching, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-abel2-218 on main 0b0c2f4; only changes to verified or unverified merged
rerun 2026-12-17 (#218): the 163 unverified Abel equations of chapter 1, exchanged variables (Riccati in exp(k x)), 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-abel3-218 on pz-abel2-218 20b4ddd; only changes to verified or unverified merged
rerun 2026-12-18 (#218): the 358 unverified linear equations of second order, Gauss solutions symmetric about the midpoint and at infinity, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-legendre-218 on pz-abel3-218 76602ff; only changes to verified or unverified merged
rerun 2026-12-18 (#218): the 347 unverified linear equations of second order, Mathieu functions, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-mathieu-218 on pz-legendre-218 86681b3; only changes to verified or unverified merged
rerun 2026-12-18 (#218): the 99 first-order equations with an integrating factor mu(z) (z = x, y, x -+ y, x**2 -+ y**2, x y, y/x), 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-exact-218 on main 7c27f58; only changes to verified or unverified merged
rerun 2026-12-18 (#218): the 242 first-order equations y' = M/N with M, N polynomials of degree <= 3, x as a function of y or of an invariant line, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-lines-218 on main 4ca3286; only changes to verified or unverified merged
rerun 2026-12-18 (#218): the 267 unverified equations, residual check with antiderivatives in y(x) and indefinite integrals inside integrals, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-verify-218 on main 89c15ac; only changes to verified or unverified merged
rerun 2026-12-18 (#218): the 140 unverified equations, residual check with antiderivatives at limits that are expressions in x and y(x), 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-verify2-218 on main 1c4ffed; only changes to verified or unverified merged
rerun 2026-12-19 (#218): the 116 unverified equations, residual check with repeated integrals and expanded arguments of arbitrary functions, derivative check of antiderivatives without underflow, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-verify2-218 on main 1c4ffed; only changes to verified or unverified merged
rerun 2026-12-19 (#218): the 85 unsolved or timed-out equations of order >= 2 linear in y**2, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-higher-218 on main 0c8bf31; only changes to verified or unverified merged
rerun 2026-12-19 (#218): the 15 unsolved or timed-out equations of order >= 2 linear in x(y) or x(y)**2, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-schwarz-218 on main 4ef7902; only changes to verified or unverified merged
rerun 2026-12-19 (#218): the 681 unsolved or timed-out linear equations of order 3 and 4 (3.1, 4.1), 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-timeouts-218 on main f3623c4; only changes to verified or unverified merged
rerun 2026-12-20 (#218): the 595 unsolved or timed-out linear equations of order 3, 4 and higher (3.1, 4.1, 5.1), constant coefficients and Euler equations by characteristic roots, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-41-218 on main 01c92dd; only changes to verified or unverified merged
rerun 2026-12-20 (#218): the 99 unverified equations, residual check with Mathieu values free, strict re-evaluation, one antiderivative per integrand, 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-unv3-218 on main 8bbd447; only changes to verified merged; 1.2.6.52 unverified now (sqrt branch at other points)
rerun 2026-12-20 (#218): the 87 unsolved or timed-out exact equations of order ≥ 2 (a first integral by `first_integral`), 1 process (PZ_PROCESSES=1), nice 19, ionice idle, MemoryMax=6G, CPUQuota=100%, timeout 20 s, branch pz-nl-218 on main dd25210; only changes to verified or unverified merged
