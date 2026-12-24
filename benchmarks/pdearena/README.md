# PDEArena: delierium's symmetries against numerical PDE data (#262)

[PDEArena](https://github.com/pdearena/pdearena)'s smoke data (`NavierStokes-2D`):
incompressible 2D Navier-Stokes with a buoyancy-driven, advected scalar s, in a closed box
32 x 32 (no-slip walls), 128 x 128 cells, ν = 0.01, b = 0.5, solver step Δt = 1.5
(PhiFlow 2.1, semi-Lagrangian advection, explicit diffusion, pressure projection).
Vorticity form, no pressure (the data has none), ω = v_x − u_y:

    ω_t + u ω_x + v ω_y − ν Δω − b s_x = 0,   s_t + u s_x + v s_y = 0,   Δψ + ω = 0

## 1. Symmetries (`symmetries.py`, 2 s)

An infinite algebra: translations in x, y, t; s → s + c; f(t) ∂x + f′ y ∂ψ and
g(t) ∂y − g′ x ∂ψ (generalized Galilean boosts); h(t) ∂ψ; the scaling
x → λx, t → λ²t, ψ unchanged, ω → ω/λ², s → s/λ³. There is no rotation (buoyancy).

## 2. Residual of the stored data (`residual.py`)

The test files keep 14 frames 6.46 time units apart; in that time the flow moves about
25 cells. The relative residual of the original data is already 0.70 (ω) and 0.87 (s),
and symmetries and controls (wrong transformations) give the same, so the data cannot
check symmetries pointwise.

## 3. Commutation with the solver (`commute.py`)

PDEArena's step, rerun from a warmed-up state X0 (8 steps from its random initial smoke).
For a transformation T, the trajectory from T(X0) is compared with T applied to the
trajectory; relative error after 2, 4, ..., 12 steps (`commute-2026-12-21.txt`):

| Transformation | closed box (PDEArena) | periodic |
|---|---|---|
| reflection x → L − x | 2e-5 - 5e-5 | 1e-6 - 1e-5 |
| scaling λ = 2 (s / λ³) | 0 | 0 |
| s → s + c | ∝ c (1e-1 at c = 1, 3e-3 at c = 0.01) | 0.25 - 0.77 |
| translation x, 5 cells | 0.19 - 0.57 | 1e-6 - 8e-6 |
| Galilean boost, 1 cell per step | 0.19 - 0.78 | 0.07 - 0.18 |
| controls: reflection y, scaling with s / λ | 0.45 - 1.1 | 0.41 - 1.4 |

- Of the symmetries of the PDE, only the reflection, the scaling and s → s + c are
  symmetries of PDEArena's problem; the walls break translations and boosts. In the
  box, s → s + c adds the force (0, b c), a gradient that the projection removes up to the
  tolerance of the pressure solve (error ∝ c).
- Periodic: translations hold exactly. s → s + c then accelerates the fluid uniformly, so
  it is no longer a symmetry.
- The Galilean boost fails even in a periodic box: the semi-Lagrangian step traces back
  with the velocity at the arrival point at the old time, so the scheme is not Galilean
  invariant at Δt = 1.5. Symmetry data augmentation (Brandstetter et al. 2022) with boosts
  is therefore not exact for this data, not even periodically.

## 4. Exact solutions as test cases (`exact.py`, `exact_solver.py`)

`exact.py`: delierium's `similarity_reduction` by the translation l ∂x − k ∂y makes the
smoke system linear. With ξ = kx + ly, K² = k² + l² it gives a **stratified shear flow**,
exact with buoyancy and viscosity:

    s = S cos ξ,   ψ = −(b k S / (ν K⁴)) (1 − exp(−ν K² t)) sin ξ

The Galilean boost x → x + U t, ψ → ψ + U y moves it. **Taylor-Green**, ψ = A sin kx sin ky
exp(−2νk²t), s = 0, is not invariant under a translation (its nonlinear terms vanish because
ω = 2k²ψ) and tests the nonlinear part. All are checked symbolically.

`exact_solver.py` starts PDEArena's step from them (periodic box, N = 128 unless given,
velocities about 1) and compares at T = 12, at rest and in a frame moving 8 cells per
PDEArena step. Relative errors of the velocity (`exact_solver-2026-12-24.txt`):

| Flow | Δt = 1.5 | 0.375 | 0.1875 | 0.047 |
|---|---|---|---|---|
| shear, k = (1, 0), at rest | 3e-4 | 7e-5 | 4e-5 | 9e-6 |
| shear, k = (1, 0), moving | 3e-4 | 7e-5 | 4e-5 | 0.056 |
| shear, k = (1, 2), at rest | 0.010 | 0.016 | 0.017 | 0.018 |
| shear, k = (1, 2), moving | 0.010 | 0.016 | 0.017 | 0.067 |
| Taylor-Green, at rest | 0.39 | 0.17 | 0.16 | 0.17 |
| Taylor-Green, moving | 1.01 | 0.45 | 0.28 | 0.30 |

- At PDEArena's Δt = 1.5 (a flow of speed 1 crosses 6 cells per step) the solver is accurate
  for shear flows and 39 % off for Taylor-Green after 8 steps.
- **Boost error against Δt:** moving run against the shifted run at rest, Taylor-Green,
  N = 256: 0.40, 0.23, 0.12, 0.07 for Δt = 0.375, 0.1875, 0.094, 0.047. The Galilean
  invariance is broken at first order in Δt. For the shear flows, whose velocity is constant
  along the streamlines, the frame costs 1e-7 (k = (1, 0)) and 1e-3 (k = (1, 2)) while it moves
  whole cells per step.
- Smaller steps do not help below one cell per step: the linear interpolation then acts as a
  viscosity |U| h/2 (1 − c), c = cells per step. For the shear k = (1, 0) in the moving frame
  this predicts 0.038 and 0.056 for the last two Δt; measured 0.038 and 0.056. At U = 1.33 it
  is about 0.08 (c = 1/2), eight times ν = 0.01.
- The error at rest for the smallest Δt is 0.29, 0.17, 0.09 for N = 64, 128, 256 (Taylor-Green):
  first order in h, so the solver does converge to the exact solution.

For symmetry data augmentation: a boosted copy of this data differs from what the solver
would compute by O(Δt), at Δt = 1.5 by 0.75 of the flow (Taylor-Green, this frame speed).

## Running it

Data: one test file of 131 MiB (`NavierStokes2D_test_126488_0.50000.h5`, 25 trajectories)
from huggingface.co/datasets/pdearena/NavierStokes-2D. `symmetries.py`: delierium's venv.
`residual.py`: Python 3.13 with h5py, numpy, scipy. `commute.py`: phiflow 2.1 requires
numpy < 1.24, so Python 3.11 (`uv venv -p 3.11; uv pip install "phiflow==2.1" "numpy<1.24"
scipy`); `commute.py 1` (seed) takes about 3 minutes on one core. `exact.py`: delierium's venv,
seconds. `exact_solver.py green 8 256` (flow, frame, N) is the slowest run, under 3 minutes.

Run 2026-12-21: AMD Ryzen 9 7900X, Ubuntu 26.04.1 LTS (Linux 7.0.0-48), one process,
nice 19, CPUQuota 100 %; delierium 2.14.0 (Python 3.14.4, SymPy 1.14.0); phiflow 2.1.0
(Python 3.11.16, numpy 1.23.5); PDEArena 78a8b03.
Section 4, 2026-12-24: the same computer and versions, delierium 2.15.0, eight runs at a time
with one thread each, nice 19.
