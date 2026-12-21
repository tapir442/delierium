# PDEArena: delierium's symmetries against numerical PDE data (#262, pilot)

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

## Running it

Data: one test file of 131 MiB (`NavierStokes2D_test_126488_0.50000.h5`, 25 trajectories)
from huggingface.co/datasets/pdearena/NavierStokes-2D. `symmetries.py`: delierium's venv.
`residual.py`: Python 3.13 with h5py, numpy, scipy. `commute.py`: phiflow 2.1 requires
numpy < 1.24, so Python 3.11 (`uv venv -p 3.11; uv pip install "phiflow==2.1" "numpy<1.24"
scipy`); `commute.py 1` (seed) takes about 3 minutes on one core.

Run 2026-12-21: AMD Ryzen 9 7900X, Ubuntu 26.04.1 LTS (Linux 7.0.0-48), one process,
nice 19, CPUQuota 100 %; delierium 2.14.0 (Python 3.14.4, SymPy 1.14.0); phiflow 2.1.0
(Python 3.11.16, numpy 1.23.5); PDEArena 78a8b03.
