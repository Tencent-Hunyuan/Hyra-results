# Matbench Discovery

`mat-flash` and `mat-pro` (Mat-Flash-V1.5 and Mat-Pro-V1.5 in the technical report) were evaluated
with the Matbench Discovery protocol. These are our own evaluations; the models have not yet been
submitted to the Matbench Discovery leaderboard.

| Model | Parameters | WBM F1 (unique) | WBM MAE (meV/atom) | RMSD AUC | $\kappa_{103}$ SRME | CPS (full / card) |
|---|---:|---:|---:|---:|---:|---:|
| `mat-pro` | 24.4 M | 0.941 | 16 | 0.833 | 0.0800 | 0.93760 / 0.93778 |
| `mat-flash` | 2.97 M | 0.843 | 28 | 0.731 | 0.5135 | 0.79172 / 0.79190 |

## Protocol

- Discovery and geometry: all 256,963 WBM crystals relaxed in FP32 with FIRE and the ASE
  `FrechetCellFilter` (`fmax` 0.02 eV/Å, at most 500 steps); F1 and MAE over the 215,488 unique
  prototypes.
- Thermal conductivity: 300 K lattice thermal conductivity of the 103 PhononDB crystals with
  `phono3py` and 0.03 Å displacements, in FP32. `mat-pro` completes all 103 crystals without
  failures or imaginary modes; `mat-flash` has one failed crystal.
- CPS $= 0.5\,\mathrm{F1} + 0.1\,\mathrm{AUC}_{\mathrm{RMSD}} + 0.4\,(1 - \kappa_{\mathrm{SRME}}/2)$.
  "Card" is computed from the metrics rounded as on the leaderboard model cards; "full" from the
  unrounded metrics.
- No fitted energy shift is applied to the WBM predictions.

## Comparison with published models

The geometry term is scored with the `pymatgen` `StructureMatcher`, whereas the leaderboard uses its
own structure matcher. Scored the same way as `mat-pro`, the best published model,
DPA-4.1-Max-OAM-PFT, reaches CPS 0.93747 full / 0.93766 card (published: 0.93757 / 0.93776). The
difference between `mat-pro` and DPA-4.1-Max is smaller than the effect of the choice of matcher, so
we regard the two as on par. `mat-flash` (0.79190 card) is above DPA-4.1C-Air-OAM (0.75071).

## Disclosure

The training data are OMat24, MPtrj, sAlex and a filtered 7,431-material subset (7,431 FC2 /
5,469 FC3; see [`pft_splits/`](pft_splits/README.md) for the exact filtering funnel and kept
`mp-id` lists) of MDR Phonon PBE. WBM discovery and geometry results and PhononDB conductivity
results informed the selection of the released materials checkpoints.
