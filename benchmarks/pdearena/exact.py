"""#262, part 4: exact solutions of PDEArena's smoke equations from delierium's
symmetries, for exact_solver.py. Every solution is checked in the equations."""

from sympy import Function, cos, diff, exp, simplify, sin, symbols

from delierium import similarity_reduction

x, y, t = symbols("x y t")
k, l, nu, b, S, A, U = symbols("k l nu b S A U", positive=True)
ps, om, s = (Function(n)(x, y, t) for n in ("ps", "om", "s"))


def lap(f):
    return diff(f, x, 2) + diff(f, y, 2)


def equations(ps, om, s):
    return [
        diff(om, t)
        + diff(ps, y) * diff(om, x)
        - diff(ps, x) * diff(om, y)
        - nu * lap(om)
        - b * diff(s, x),
        lap(ps) + om,
        diff(s, t) + diff(ps, y) * diff(s, x) - diff(ps, x) * diff(s, y),
    ]


def boosted(ps):
    """The Galilean boost t d/dx + y d/dps, finite: x -> x + U t, u -> u + U."""
    return ps.subs(x, x - U * t) + U * y


# invariant under the translation l d/dx - k d/dy
r = similarity_reduction(equations(ps, om, s), (l, -k, 0, 0, 0, 0), [ps, om, s], [x, y, t])
print("reduced by l d/dx - k d/dy, similarity variables", r.similarity_variables)
for e in r.equations:
    print("  0 =", e)

xi, K2 = k * x + l * y, k**2 + l**2
solutions = {
    # s = S cos(xi) solves the third equation, the first is linear then
    "stratified shear": (
        -b * k * S / (nu * K2**2) * (1 - exp(-nu * K2 * t)) * sin(xi),
        S * cos(xi),
    ),
    # not invariant: om = 2 k^2 ps makes the nonlinear terms vanish
    "Taylor-Green": (A * sin(k * x) * sin(k * y) * exp(-2 * nu * k**2 * t), 0 * x),
}
for name, (psi, smoke) in solutions.items():
    for label, p, c in (
        (name, psi, smoke),
        (f"{name}, boosted", boosted(psi), smoke.subs(x, x - U * t)),
    ):
        residuals = [simplify(e) for e in equations(p, -lap(p), c)]
        print(f"{label}: ps = {p}, s = {c}; residuals {residuals}")
        assert residuals == [0, 0, 0]
