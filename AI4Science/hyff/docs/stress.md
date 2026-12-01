# Stress, Virials and Crystal Mechanics

All eleven HyFF models (`presto`..`largo`, `mat-flash`, `mat-pro`, `mol-flash`, `mol-pro`,
`mat-flash-omat`, `mat-pro-omat`) compute
conservative analytical stress tensors via symmetric cell-strain automatic differentiation.

## Sign and unit conventions

HyFF follows the **ASE** convention:

$$\sigma_{\alpha\beta} = +\frac{1}{V} \frac{\partial E}{\partial \varepsilon_{\alpha\beta}} \quad [\text{eV/\AA}^3]$$

where $V = |\det(\mathbf{C})|$ is the cell volume and $\mathbf{C}$ has lattice vectors in **rows**
($\mathbf{r}' = \mathbf{r}(\mathbf{I} + \boldsymbol{\varepsilon})$,
$\mathbf{C}' = \mathbf{C}(\mathbf{I} + \boldsymbol{\varepsilon})$ with symmetric
$\boldsymbol{\varepsilon} = \tfrac{1}{2}(\boldsymbol{\eta} + \boldsymbol{\eta}^\top)$).

- **Voigt order** (shape `(6,)`): `[xx, yy, zz, yz, xz, xy]` (matches `ase.Atoms.get_stress(voigt=True)`).
- **Full symmetric tensor** (shape `(3, 3)`): pass `voigt=False` (matches TorchSim).
- **Virial** (eV): $\mathbf{W} = -V \boldsymbol{\sigma}$ (`hyff.stress_to_virial`, `hyff.virial_to_stress`).
- **Pressure** (GPa): $P = -\tfrac{1}{3}\mathrm{tr}(\boldsymbol{\sigma}) \times 160.2176634$.

Helper conversions are exported directly from `hyff`:

```python
import hyff

virial_eV = hyff.stress_to_virial(stress_voigt, cell)     # W = -V * sigma
stress_again = hyff.virial_to_stress(virial_eV, cell)     # sigma = -W / V
stress_3x3 = hyff.voigt_to_tensor(stress_voigt)           # (6,) -> (3, 3)
stress_6 = hyff.tensor_to_voigt(stress_3x3)               # (3, 3) -> (6,)
```

## Python, ASE, Engine and CLI usage

```python
import hyff
from ase.build import bulk
from ase.filters import FrechetCellFilter
from ase.optimize import BFGS

# 1. Single-structure Python API (CPU or CUDA)
model = hyff.load("mat-pro", device="cuda")
atoms = bulk("Si", "diamond", a=5.47, cubic=True)
energy, forces, stress = model.energy_forces_stress(atoms.positions, atoms.numbers, atoms.cell.array)

# 2. Fixed-cell fast CUDA engine (stress via compiled strain adjoint)
with hyff.create_engine("mat-pro", atoms.positions, atoms.numbers, atoms.cell.array) as eng:
    energy, forces, stress = eng.energy_forces_stress(atoms.positions)

# 3. Variable-cell crystal relaxation with ASE FrechetCellFilter
atoms.calc = hyff.HyFFCalculator("mat-pro", device="cuda")
BFGS(FrechetCellFilter(atoms)).run(fmax=1e-4)
```

Command line (writes `stress_eV_A3` and `virial_eV` to the output NPZ):

```bash
hyff infer --model mat-pro --system crystal.npz --output out.npz --stress
```

## Crystal physics validation (GPU, strict FP32)

Analytic vs. central finite-difference stress agrees to **$7.0 \times 10^{-6}\,\text{eV/\AA}^3$**
(`0.0011 GPa`) for `mat-pro` and **$1.4 \times 10^{-5}\,\text{eV/\AA}^3$** (`0.0022 GPa`) for
`mat-flash`. Equilibrium lattice constants $a_0$ (via `FrechetCellFilter` + BFGS from 2% strained
cells), Birch–Murnaghan EOS bulk moduli $B_0$, and cubic elastic constants ($C_{11}, C_{12}, C_{44}$
with internal ion relaxation):

| Crystal | Property | PBE ref | `mat-pro` (24.4 M) | `mat-flash` (2.97 M) |
|---|---|---:|---:|---:|
| **Si** (diamond) | $a_0$ (Å) / $B_0$ (GPa) | 5.469 / 88.5 | **5.469 / 89.9** | 5.462 / 73.6 |
| | $C_{11}$ / $C_{12}$ / $C_{44}$ (GPa) | 153 / 57 / 74 | **154.7 / 57.9 / 75.4** | 103.1 / 54.0 / 43.9 |
| **MgO** (rocksalt) | $a_0$ (Å) / $B_0$ (GPa) | 4.254 / 151.0 | **4.256 / 151.1** | 4.254 / 147.9 |
| | $C_{11}$ / $C_{12}$ / $C_{44}$ (GPa) | 272 / 91 / 144 | **272.6 / 89.7 / 140.3** | 263.5 / 88.0 / 133.0 |
| **GaAs** (zincblende) | $a_0$ (Å) / $B_0$ (GPa) | 5.750 / 61.0 | **5.747 / 60.0** | 5.725 / 61.5 |
| | $C_{11}$ / $C_{12}$ / $C_{44}$ (GPa) | 99 / 42 / 51 | **99.5 / 40.7 / 51.0** | 87.4 / 47.1 / 32.2 |
| **NaCl** (rocksalt) | $a_0$ (Å) / $B_0$ (GPa) | 5.695 / 24.0 | **5.688 / 23.6** | 5.686 / 24.2 |
| | $C_{11}$ / $C_{12}$ / $C_{44}$ (GPa) | 49 / 11.5 / 12.6 | **47.9 / 11.5 / 12.2** | 51.9 / 12.3 / 13.0 |
| **Al** (fcc) | $a_0$ (Å) / $B_0$ (GPa) | 4.040 / 77.5 | **4.033 / 76.3** | 4.039 / 73.3 |
| | $C_{11}$ / $C_{12}$ / $C_{44}$ (GPa) | 104 / 62 / 29 | **98.7 / 65.7 / 29.9** | 108.6 / 59.0 / 30.2 |
| **Cu** (fcc) | $a_0$ (Å) / $B_0$ (GPa) | 3.635 / 138.0 | **3.622 / 143.6** | 3.620 / 136.9 |
| | $C_{11}$ / $C_{12}$ / $C_{44}$ (GPa) | 171 / 121 / 76 | **181.5 / 126.4 / 74.5** | 175.6 / 121.9 / 79.4 |
