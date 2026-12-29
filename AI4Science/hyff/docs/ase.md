# ASE Calculator

```python
from ase.build import bulk
from ase.filters import FrechetCellFilter
from ase.optimize import BFGS
from hyff.calculator import HyFFCalculator

atoms = bulk("Si", "diamond", a=5.55, cubic=True)
atoms.calc = HyFFCalculator("mat-pro")              # or "mat-flash", "mol-pro", "mol-flash", "presto".."largo"
BFGS(FrechetCellFilter(atoms)).run(fmax=1e-4)
print(atoms.get_potential_energy(), atoms.get_forces(), atoms.get_stress())
```

The calculator requires ASE (`pip install ase`). It implements `energy` (eV), `free_energy`
(equal to energy), `forces` (eV/Å), and `stress` (eV/Å³, ASE Voigt `[xx, yy, zz, yz, xz, xy]`,
sign $\sigma = +(1/V)\partial E/\partial \varepsilon$) for all eleven models and explicit fine-tuned
checkpoints (`HyFFCalculator(weights="ft/best")`).

## Charge, spin and periodicity

- Total charge and spin multiplicity $2S+1$ are read from `atoms.info["charge"]` and
  `atoms.info["multiplicity"]` (or `atoms.info["spin"]`, the OMol25 convention). Without them,
  the calculator defaults (`charge=0`, `multiplicity=1`) apply.
- `pbc=False` evaluates an isolated system (requesting `stress` raises `PropertyNotImplementedError`);
  `pbc=True` evaluates a fully 3D-periodic cell. Mixed periodicity is refused; model slabs with
  `pbc=True` and vacuum along the surface normal.

## Engines and variable-cell relaxation

| `engine` | Device | Use |
|---|---|---|
| `fast` | NVIDIA CUDA | repeated fixed-cell and variable-cell (`FrechetCellFilter`, NPT) evaluations of one system (CUDA-graphed engine with in-place cell updates) |
| `eager` | CPU, AMD ROCm, or NVIDIA CUDA | high-throughput screening across many distinct structures, small-displacement phonon finite differences, AMD GPUs |
| `auto` (default) | | `fast` on NVIDIA CUDA, `eager` on AMD GPUs and CPU |

- For `mat-flash`, `mat-pro`, `mol-flash`, `mol-pro`, `mat-flash-omat` and `mat-pro-omat`, `engine="fast"` captures single-step CUDA
  graphs for both `energy_forces` and `energy_forces_stress` and updates the periodic cell in place
  via `set_cell` during `FrechetCellFilter`, `ExpCellFilter`, or NPT runs without recapturing CUDA
  graphs (falling back to the shared eager FP32 GPU `Model` only if a cell deforms beyond the
  in-place Ewald/SPME tolerance of 10% relative norm / 25% volume or shrinks below the neighbor
  search radius).
- On NVIDIA H20 (Si-2048, 2,048 atoms, E+F+S), `HyFFCalculator(..., engine="auto")` runs `mat-flash`
  at `1.10 ms/step` (fixed cell) / `1.52 ms/step` (variable cell) and `mat-pro` at `43.5 ms/step`
  (fixed cell) / `47.7 ms/step` (variable cell).
- For `presto`–`largo`, in-place cell updates reuse the compiled engine for energy and forces, and
  stress requests use the shared eager GPU `Model`.
- When sweeping many unrelated structures in one process (such as WBM screening) or running
  small-displacement anharmonic phonon finite differences (`phono3py` FC3 at ±0.03 Å), pass
  `engine="eager"` to run native FP32 without per-system compilation.

## MD with ASE vs `hyff.Simulation`

ASE integrators (`VelocityVerlet`, `Langevin`, `NPTBerendsen`) work directly with `HyFFCalculator`,
including stress-driven barostats. For production fixed-topology MD at peak GPU throughput (zero
host-device round trips per step), prefer `hyff.Simulation` (`hyff md`), which runs `mat-flash`
at `0.398 ms/step` and `mol-flash` at `0.518 ms/step` on NVIDIA H20. See [stress.md](stress.md)
and [md.md](md.md).
