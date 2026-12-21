"""#262 pilot, part 2: do delierium's symmetries commute with PDEArena's solver?

PDEArena's smoke step (pdedatagen/navier_stokes.py, phiflow 2.1, numpy backend) from a
warmed-up state X0: trajectory X_k. For a transformation T: trajectory Y_k from T(X0).
A symmetry of the discrete problem gives Y_k = T(X_k); the relative error is printed.
"""

import sys

import numpy as np
from phi import math
from phi.flow import (
    Box,
    CenteredGrid,
    Noise,
    StaggeredGrid,
    advect,
    channel,
    diffuse,
    extrapolation,
    fluid,
    spatial,
)

N, L, DT, NU, B = 128, 32.0, 1.5, 0.01, 0.5  # navierstokes2d.yaml (dt = (102 - 18) / 56)
STEPS, WARMUP = 12, 8


class State:
    def __init__(self, s, vx, vy, length=L, dt=DT, periodic=False):
        self.s, self.vx, self.vy = s, vx, vy
        self.length, self.dt, self.periodic = length, dt, periodic

    def like(self, s, vx, vy, **kw):
        args = {"length": self.length, "dt": self.dt, "periodic": self.periodic} | kw
        return State(s, vx, vy, **args)

    def grids(self):
        box = Box[0 : self.length, 0 : self.length]
        ev = extrapolation.PERIODIC if self.periodic else extrapolation.ZERO
        es = extrapolation.PERIODIC if self.periodic else extrapolation.BOUNDARY
        s = CenteredGrid(math.tensor(self.s, spatial("x,y")), es, x=N, y=N, bounds=box)
        comps = [math.tensor(self.vx, spatial("x,y")), math.tensor(self.vy, spatial("x,y"))]
        v = StaggeredGrid(math.stack(comps, channel("vector")), ev, x=N, y=N, bounds=box)
        return s, v

    def step(self):
        smoke, velocity = self.grids()
        smoke = advect.semi_lagrangian(smoke, velocity, self.dt)
        buoyancy_force = (smoke * (0, B)).at(velocity)
        velocity = advect.semi_lagrangian(velocity, velocity, self.dt) + self.dt * buoyancy_force
        velocity = diffuse.explicit(velocity, NU, self.dt)
        velocity, _ = fluid.make_incompressible(velocity)
        return self.like(*arrays(smoke, velocity))

    def norm(self):
        return np.sqrt(sum(np.sum(a**2) for a in (self.s, self.vx, self.vy)))

    def minus(self, other):
        return self.like(self.s - other.s, self.vx - other.vx, self.vy - other.vy)


def arrays(smoke, velocity):
    return (
        smoke.values.numpy(("x", "y")),
        velocity.values.vector[0].numpy(("x", "y")),
        velocity.values.vector[1].numpy(("x", "y")),
    )


def initial(seed, periodic):
    math.seed(seed)
    box = Box[0:L, 0:L]
    es = extrapolation.PERIODIC if periodic else extrapolation.BOUNDARY
    ev = extrapolation.PERIODIC if periodic else extrapolation.ZERO
    smoke = abs(CenteredGrid(Noise(scale=11.0, smoothness=6.0), es, x=N, y=N, bounds=box))
    velocity = StaggeredGrid(0, ev, x=N, y=N, bounds=box)
    x = State(*arrays(smoke, velocity), periodic=periodic)
    for _ in range(WARMUP):
        x = x.step()
    return x


def trajectory(x):
    out = [x]
    for _ in range(STEPS):
        out.append(out[-1].step())
    return out


# transformations: state, step index k -> state
def reflect_x(x, k):
    vx = np.roll(x.vx[::-1], 1, axis=0) if x.periodic else x.vx[::-1]  # faces i -> N - i
    return x.like(x.s[::-1], -vx, x.vy[::-1])


def reflect_y(x, k):  # control: buoyancy points in y
    return x.like(x.s[:, ::-1], x.vx[:, ::-1], -x.vy[:, ::-1])


def shift_s(c):
    def t(x, k):
        return x.like(x.s + c, x.vx, x.vy)

    return t


def scale(lam, s_power=3):
    def t(x, k):
        return x.like(x.s / lam**s_power, x.vx / lam, x.vy / lam, length=lam * L, dt=lam**2 * DT)

    return t


def translate_x(cells):  # box: control (walls); periodic: symmetry
    def t(x, k):
        def r(a):
            return np.roll(a, cells, axis=0)

        return x.like(r(x.s), r(x.vx), r(x.vy))

    return t


def boost_x(cells_per_step, with_velocity=True):
    """x -> x + eps t, u -> u + eps, eps = cells_per_step * h / dt."""

    def t(x, k):
        eps = cells_per_step * (x.length / N) / x.dt

        def r(a):
            return np.roll(a, cells_per_step * k, axis=0)

        return x.like(r(x.s), r(x.vx) + (eps if with_velocity else 0.0), r(x.vy))

    return t


def check(name, xs, t):
    ys = trajectory(t(xs[0], 0))
    errs = [ys[k].minus(t(xs[k], k)).norm() / t(xs[k], k).norm() for k in range(len(xs))]
    print(f"{name:52s} " + " ".join(f"{e:8.1e}" for e in errs[2::2]), flush=True)


def main(seed):
    for periodic in (False, True):
        xs = trajectory(initial(seed, periodic))
        print(
            f"\n{'periodic' if periodic else 'closed box (PDEArena)'}: seed {seed},",
            f"steps 2, 4, ..., {STEPS}",
        )
        cases = [
            ("reflection x -> L - x (symmetry)", reflect_x),
            ("s -> s + 1 (symmetry)", shift_s(1.0)),
            ("s -> s + 0.01 (symmetry)", shift_s(0.01)),
            ("scaling lam = 2, s / lam^3 (symmetry)", scale(2.0)),
            ("scaling lam = 2, s / lam (control)", scale(2.0, 1)),
            ("reflection y -> L - y (control: buoyancy)", reflect_y),
            ("translation x by 5 cells", translate_x(5)),
            ("Galilean boost, 1 cell per step", boost_x(1)),
            ("shift 1 cell per step, u unchanged (control)", boost_x(1, False)),
        ]
        for name, t in cases:
            check(name, xs, t)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
