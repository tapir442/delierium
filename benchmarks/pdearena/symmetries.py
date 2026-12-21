import time

from sympy import Function, Rational, diff, symbols

from delierium import lie_symmetries

x, y, t = symbols("x y t")
ps, om, s = (Function(n)(x, y, t) for n in ("ps", "om", "s"))
nu, b = Rational(1, 100), Rational(1, 2)  # PDEArena navierstokes2d.yaml


def lap(f):
    return diff(f, x, 2) + diff(f, y, 2)


eqs = [
    diff(om, t)
    + diff(ps, y) * diff(om, x)
    - diff(ps, x) * diff(om, y)
    - nu * lap(om)
    - b * diff(s, x),
    lap(ps) + om,
    diff(s, t) + diff(ps, y) * diff(s, x) - diff(ps, x) * diff(s, y),
]
t0 = time.time()
L = lie_symmetries(eqs, [ps, om, s], [x, y, t])
print("dimension", L.dimension() if callable(getattr(L, "dimension", None)) else L.dimension)
for g in L.generators():
    print(g)
print(f"{time.time() - t0:.1f} s")
