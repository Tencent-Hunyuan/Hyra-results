# PARP1 docking

Design drug-like molecules for the PARP1 target (DOCKSTRING setting) that
minimise `Vina score + 10 · (1 − QED)`. This combines docking strength with
drug-likeness.

## Result

| Metric | Previous best | Hyra |
|---|---|---|
| objective ↓ | −9.77 (Olaparib) | **−10.60** |

Baseline: Olaparib, an approved PARP1 inhibitor.

## Files

| File | Contents |
|---|---|
| `solution.json` | `target` and 25 `molecules` as SMILES |
| `solution/` | The generation, screening and docking pipeline with the receptor `parp1_receptor.pdbqt`; the entry point is `solve.sh` (needs `rdkit`, `vina`, `meeko`, `gemmi`) |

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
