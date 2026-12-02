# Filtered MDR Phonon PBE Splits for HyFF V1.5 Phonon Fine-Tuning

Both HyFF Mat-Pro-V1.5 and HyFF Mat-Flash-V1.5 used the same filtered subset of
Alexandria `MDR Phonon PBE` (Loew et al., 2025; 9,958 Materials Project crystals,
CC BY 4.0) during Stage-3 phonon fine-tuning. No external or private FC3 dataset
was used.

## FC2 Split (`mdr_phonon_pbe_fc2_7431.txt`, 7,431 materials)

Starting from the 9,958 materials in `MDR Phonon PBE`:

- `- 180`: excluded for matching any of the 70 reduced formulas in the
  Matbench Discovery `kappa_103` test set (subsuming all 78 `mp-id` and all 83
  default `StructureMatcher` overlaps) → **9,778**
- `- 489`: held-out internal validation split (seeded 5% material-level split,
  `SPLIT_SEED = 20261121`) → **9,289** train
- `- 49`: supercells with `> 192` atoms → **9,240**
- `- 13`: exact `protostructure_spglib` matches against the WBM
  `unique_prototype` test set → **9,227**
- `- 1,796`: dynamical-stability filter (`1,660` flagged `stable == False` in
  MDR `pbe.csv`, plus `136` additional entries with a commensurate
  $\Gamma$-point imaginary mode `< -0.01 THz` in DFT FC2) → **7,431** kept

## FC3 Split (`mdr_phonon_pbe_fc3_5469.txt`, 5,469 materials)

Third-order anharmonic supervision targets (`aux_fc3`) were extracted directly
from the symmetric `±`-displacement DFT forces already stored inside the public
`MDR Phonon PBE` `mp-*.yaml.bz2` files (`dx = 0.01 Å`). For two distinct equal-magnitude
`±` displacement pairs `(±v_0)` and `(±v_1)` on the same material, the even force
combination `0.5 * (F(+v) + F(-v))` cancels harmonic FC2 terms and subtracting the
two pairs cancels the equilibrium residual force `F_0` identically:

```
dPhi3(j) = -(0.5 * (F_j(+v_0) + F_j(-v_0)) - 0.5 * (F_j(+v_1) + F_j(-v_1))) / (0.5 * dx^2)
```

Starting from the 9,227 post-WBM `cap <= 192` training materials:

- `- 22`: conservative exclusion of anonymous binary `AB` prototype siblings of
  `kappa_103` (different chemistry) → **9,205**
- Require `>= 2` equal-magnitude `±` displacement pairs → **8,220**
- Deterministic DFT-only SNR `>= 50` (up to 4 disjoint pairs per material, zero
  model outputs used in selection) → **6,685**
- Intersect with the 7,431 dynamically stable FC2 set (`- 1,216` unstable) →
  **5,469** kept materials (`20,044` pair differences; strict subset of
  `mdr_phonon_pbe_fc2_7431.txt`).
