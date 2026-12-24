"""#262, part 4: PDEArena's smoke step (commute.py) against the exact solutions
of exact.py in a periodic box, at rest and in a moving frame.

    python exact_solver.py FLOW CELLS [N]

FLOW: vertical, oblique (stratified shear, k = (1, 0), (1, 2) 2 pi/L), green
(Taylor-Green); CELLS: the frame's velocity in cells per PDEArena step (1.5).
Prints for the time steps 1.5, 0.75, ... the relative errors at T = 12: of the velocity
(v, without the frame's) and of s against the exact solution, and of the velocity against
the run at rest in the moving frame (boost: 0 for a Galilean invariant scheme).
"""

import sys

import commute
import numpy as np
from commute import DT, NU, B, L, State

T, S0, V0 = 12.0, 0.1, 1.0
WAVES = {"vertical": (1, 0), "oblique": (1, 2), "green": (2, 2)}


def exact(flow, U, n, time):
    """s at the cell centres, u and v on the lower faces."""
    h = L / n
    k, l = (2 * np.pi * m / L for m in WAVES[flow])
    centre, face = (np.arange(n) + 0.5) * h, np.arange(n) * h

    def at(xs, ys):
        X, Y = np.meshgrid(xs - U * time, ys, indexing="ij")
        if flow == "green":
            f = V0 * np.exp(-2 * NU * k**2 * time)
            return 0 * X, f * np.sin(k * X) * np.cos(k * Y), -f * np.cos(k * X) * np.sin(k * Y)
        K2 = k**2 + l**2
        # ps = p sin(xi), u = ps_y, v = -ps_x
        p = -B * k * S0 / (NU * K2**2) * (1 - np.exp(-NU * K2 * time))
        xi = k * X + l * Y
        return S0 * np.cos(xi), p * l * np.cos(xi), -p * k * np.cos(xi)

    return at(centre, centre)[0], at(face, centre)[1] + U, at(centre, face)[2]


def run(flow, U, n, dt):
    x = State(*exact(flow, U, n, 0.0), dt=dt, periodic=True)
    for _ in range(round(T / dt)):
        x = x.step()
    return x


def errors(flow, U, n, dt):
    """Relative errors of the velocity and of s against the exact solution, and
    of the velocity against the run at rest, shifted by U T (whole cells)."""
    x = run(flow, U, n, dt)
    s, u, v = exact(flow, U, n, T)
    size = np.sqrt(np.sum((u - U) ** 2 + v**2))

    def distance(u, v):
        return np.sqrt(np.sum((x.vx - u) ** 2 + (x.vy - v) ** 2)) / size

    result = [distance(u, v)]
    if flow != "green":
        result.append(np.linalg.norm(x.s - s) / np.linalg.norm(s))
    if U:
        rest, cells = run(flow, 0.0, n, dt), U * T * n / L
        assert abs(cells - round(cells)) < 1e-9
        shifted = (np.roll(a, round(cells), axis=0) for a in (rest.vx, rest.vy))
        result.append(distance(*(a + b for a, b in zip(shifted, (U, 0.0), strict=True))))
    return result


def main():
    flow, cells = sys.argv[1], float(sys.argv[2])
    commute.N = n = int(sys.argv[3]) if len(sys.argv) > 3 else 128
    U = cells * (L / 128) / DT
    names = ["v", *(["s"] if flow != "green" else []), *(["boost"] if U else [])]
    for halvings in range(6):
        dt = DT / 2**halvings
        if NU * dt * (n / L) ** 2 > 0.25:  # the explicit diffusion is unstable
            continue
        values = zip(names, errors(flow, U, n, dt), strict=True)
        line = "  ".join(f"{name} {e:8.2e}" for name, e in values)
        print(f"{flow:9s} frame {cells:4.1f}  N {n:3d}  dt {dt:6.4f}  {line}", flush=True)


if __name__ == "__main__":
    main()
