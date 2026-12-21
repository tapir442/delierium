"""#262 pilot: delierium's symmetries of PDEArena's smoke system applied to its data.

Vorticity form (no pressure in the data):
  w_t + u w_x + v w_y - nu Lap w - b s_x = 0,  s_t + u s_x + v s_y = 0,  w = v_x - u_y.
Each transformation maps a trajectory to a new field; the relative residual of the
transformed field is compared with that of the original. A symmetry keeps it,
a non-symmetry (control) raises it.
"""

import sys

import h5py
import numpy as np
from scipy.ndimage import map_coordinates

NU, B = 0.01, 0.5
H = 32.0 / 128  # PhiFlow cell size (PDEArena stores Lx/(nx-1))


def load(path, k):
    g = h5py.File(path, "r")["test"]
    s = g["u"][k]
    vx, vy = g["vx"][k], g["vy"][k]
    # staggered faces -> cell centres
    u = 0.5 * (vx + np.roll(vx, -1, axis=1))
    v = 0.5 * (vy + np.roll(vy, -1, axis=2))
    u[:, -1, :] = vx[:, -1, :]
    v[:, :, -1] = vy[:, :, -1]
    t = g["t"][k]
    return t, s, u, v


def residuals(t, s, u, v, h=H, margin=8):
    dt = t[1] - t[0]

    def dx(f):
        return np.gradient(f, h, axis=1)

    def dy(f):
        return np.gradient(f, h, axis=2)

    w = dx(v) - dy(u)
    wt = np.gradient(w, dt, axis=0)
    st = np.gradient(s, dt, axis=0)
    adv_w = u * dx(w) + v * dy(w)
    lap_w = dx(dx(w)) + dy(dy(w))
    buo = B * dx(s)
    adv_s = u * dx(s) + v * dy(s)
    rw = wt + adv_w - NU * lap_w - buo
    rs = st + adv_s
    inner = (slice(1, -1), slice(margin, -margin), slice(margin, -margin))

    def n(f):
        return np.sqrt(np.mean(f[inner] ** 2))

    rel_w = n(rw) / (n(wt) + n(adv_w) + n(NU * lap_w) + n(buo))
    rel_s = n(rs) / (n(st) + n(adv_s))
    div = n(dx(u) + dy(v)) / (n(dx(u)) + n(dy(v)))
    return rel_w, rel_s, div


def shift_x(f, cells, t0_index=0):
    """f(t, x - c(t), y) for c(t) in cells, cubic interpolation, NaN outside."""
    out = np.empty_like(f)
    ny = f.shape[2]
    for k in range(f.shape[0]):
        ii, jj = np.meshgrid(np.arange(f.shape[1]) - cells[k], np.arange(ny), indexing="ij")
        out[k] = map_coordinates(f[k], [ii, jj], order=3, mode="nearest")
    return out


def boost(t, s, u, v, f, fp, axis):
    """Generalized Galilean transformation f(t) d/dx (+ f'(t) d/du): x -> x + f(t)."""
    cells = f(t - t[0]) / H
    if axis == "y":
        s, u, v = (np.swapaxes(a, 1, 2) for a in (s, u, v))
        u, v = v, u
    s2, u2, v2 = (shift_x(a, cells) for a in (s, u, v))
    if fp is not None:
        u2 = u2 + fp(t - t[0])[:, None, None]
    if axis == "y":
        s2, u2, v2 = (np.swapaxes(a, 1, 2) for a in (s2, u2, v2))
        u2, v2 = v2, u2
    margin = int(np.ceil(np.max(np.abs(cells)))) + 8
    return s2, u2, v2, margin


def main(path, k):
    t, s, u, v = load(path, k)
    rows = [("original", *residuals(t, s, u, v))]
    tau = t - t[0]
    eps = 1.0 * H / (t[1] - t[0])  # one cell per frame
    cases = [
        ("boost x, f = eps t (symmetry)", lambda q: eps * q, lambda q: eps + 0 * q, "x"),
        ("boost y, g = eps t (symmetry)", lambda q: eps * q, lambda q: eps + 0 * q, "y"),
        (
            "boost x, f = eps t^2/T (symmetry)",
            lambda q: eps * q**2 / tau[-1],
            lambda q: 2 * eps * q / tau[-1],
            "x",
        ),
        ("shift x by eps t, u unchanged (control)", lambda q: eps * q, None, "x"),
    ]
    for name, f, fp, axis in cases:
        s2, u2, v2, m = boost(t, s, u, v, f, fp, axis)
        rows.append((name, *residuals(t, s2, u2, v2, margin=m)))
        rows.append(("  same margin, original", *residuals(t, s, u, v, margin=m)))
    lam = 2.0  # scaling of delierium: x -> lam x, t -> lam^2 t, u -> u/lam, s -> s/lam^3
    rows.append(
        (
            "scaling lam = 2 (symmetry)",
            *residuals(lam**2 * t, s / lam**3, u / lam, v / lam, h=lam * H),
        )
    )
    rows.append(
        (
            "scaling lam = 2, s unscaled (control)",
            *residuals(lam**2 * t, s, u / lam, v / lam, h=lam * H),
        )
    )

    # rotation by 90 degrees: a symmetry of Navier-Stokes, broken by buoyancy
    def rot(a):
        return np.rot90(a, 1, axes=(1, 2))

    rows.append(("rotation 90 deg (control: buoyancy)", *residuals(t, rot(s), -rot(v), rot(u))))
    rows.append(("s -> s + 1 (symmetry)", *residuals(t, s + 1, u, v)))
    print(f"trajectory {k}: frames {len(t)}, dt {t[1] - t[0]:.2f}, eps {eps:.4f}")
    print(f"{'transformation':45s} {'rel res w':>10s} {'rel res s':>10s} {'div':>8s}")
    for name, rw, rs, d in rows:
        print(f"{name:45s} {rw:10.3f} {rs:10.3f} {d:8.3f}")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 0)
