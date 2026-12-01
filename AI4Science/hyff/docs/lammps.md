# LAMMPS Integration

HyFF is a many-body equivariant message-passing potential rather than a pairwise potential, so
Python integration with LAMMPS uses `fix external pf/callback` in **`units metal`** (`eV`, `Å`,
`eV/Å`, `bar`) backed by the CUDA-graphed Flash/Pro engines for both fixed-cell (`NVE`/`NVT`) and
variable-cell (`NPT` / `fix box/relax`) runs via in-place GPU cell updates.

## Working LAMMPS example (`fix external pf/callback`)

Create a short Python driver script (`run_lammps_hyff.py`):

```python
from lammps import lammps
from hyff.lammps import HyFFLAMMPSDriver

lmp = lammps()
lmp.commands_string("""
units           metal
dimension       3
boundary        p p p
atom_style      atomic

lattice         diamond 5.469
region          box block 0 2 0 2 0 2
create_box      1 box
create_atoms    1 box
mass            1 28.0855

pair_style      zero 1.0 nocoeff
pair_coeff      * *
neighbor        0.3 bin
neigh_modify    every 1 delay 1000000 check no

fix             hyff all external pf/callback 1 1
fix_modify      hyff energy yes virial yes
fix             nve all nve
velocity        all create 300.0 20261121 mom yes rot no

thermo          10
thermo_style    custom step temp pe ke etotal press
timestep        0.0005
""")

# Map LAMMPS 1-based atom type -> atomic number Z (here type 1 -> Si, Z=14)
with HyFFLAMMPSDriver("mat-flash", {1: 14}, device="cuda", engine="auto") as driver:
    lmp.set_fix_external_callback("hyff", driver.callback, lmp)
    lmp.command("run 200")
```

Setting a minimal `pair_style zero 1.0 nocoeff` and disabling CPU neighbor rebuilds avoids wasted
LAMMPS ghost-atom communication while HyFF maintains its own GPU neighbor list. `HyFFLAMMPSDriver`
also preserves canonical atom order across LAMMPS `atom_modify sort` reorders on multi-species
systems so the bound CUDA engine never recompiles mid-trajectory.

## Units and virial convention

- **Positions**: Å (passed directly from LAMMPS `x`).
- **Box**: Converted from LAMMPS `(boxlo, boxhi, xy, yz, xz)` to row-vector cell `(3, 3)` via
  `hyff.lammps.lammps_box_to_cell`.
- **Energy**: eV (passed to `fix_external_set_energy_global`).
- **Forces**: eV/Å (written in place into `fext`).
- **Global virial**: `W = -V * sigma` in eV, reordered from ASE Voigt `[xx, yy, zz, yz, xz, xy]`
  to LAMMPS order `[xx, yy, zz, xy, xz, yz]` via `hyff.lammps.hyff_virial_to_lammps_6` and passed to
  `fix_external_set_virial_global` (LAMMPS divides by $V$ internally to report pressure in bar).

## Measured performance (NVIDIA H20)

Measured end-to-end with `lammps 2025.07.22` (`fix external pf/callback`, `virial yes`):

| System | Model | `hyff.Simulation` (NVE) | LAMMPS NVE (`virial yes`) | LAMMPS NPT (`fix npt`) |
|---|---|---:|---:|---:|
| Si-2048 (2,048 atoms) | `mat-flash` | 0.38 ms/step | 0.90 ms/step | 1.30 ms/step |
| Si-2048 (2,048 atoms) | `mat-pro` | 41.9 ms/step | 43.0 ms/step | 44.2 ms/step |
| Water-2586 (2,586 atoms) | `mol-flash` | 0.54 ms/step | 1.07 ms/step | 1.53 ms/step |
| Water-2586 (2,586 atoms) | `mol-pro` | 76.3 ms/step | 78.5 ms/step | 79.5 ms/step |

- **Single-GPU production MD**: `hyff.Simulation` (`hyff md`) avoids the per-step host coordinate
  and force copy (~0.5 ms on ~2,000 atoms). For Pro models, LAMMPS overhead is under 3%.
- **Multi-rank MPI LAMMPS**: `HyFFLAMMPSDriver.callback` runs on single-rank LAMMPS directly;
  native C++/KOKKOS domain-decomposed `pair_style hyff` is planned for a future release.
