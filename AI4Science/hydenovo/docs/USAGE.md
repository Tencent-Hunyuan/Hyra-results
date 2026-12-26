# HyDeNovo-1.0 Inference Usage Guide

HyDeNovo-1.0 runs **standalone** with four lightweight Python dependencies (`torch`, `safetensors`, `numpy`, `pyyaml`) — no external runtime repository, `atomworks`, `biotite`, or `lightning` installation is required.

---

## 0. Installation & Checkpoints

```bash
pip install -e .
bash weights/download.sh          # downloads flow, bio_vavae, sitehead_v15_unified + verifies SHA-256
python -m hydenovo info           # confirm local weights and model spec
```

To re-verify local weights at any time:

```bash
(cd weights && sha256sum -c sha256sums.txt)
```

See [CHECKPOINTS.md](CHECKPOINTS.md) for file sizes and SHA-256 checksums, and [EFFICIENCY.md](EFFICIENCY.md) for throughput and VRAM tuning.

---

## Scenario Overview

| Scenario | CLI | Python API | Input | Output |
|---|---|---|---|---|
| 1. De novo monomer | `python -m hydenovo generate --task monomer` | `model.generate_monomer(...)` | Length `L` | All-atom `.cif` / `.pdb` + sequence |
| 2. PPI binder | `python -m hydenovo generate --task ppi` | `model.generate_ppi_binder(...)` | Target `.pdb`/`.cif`, binder `L`, optional hotspots | Complex `.cif` / `.pdb` |
| 3. Motif scaffolding | `python -m hydenovo generate --task motif` | `model.generate_motif_scaffold(...)` | Motif `.pdb`/`.cif`, contig `--segments` | Scaffolded `.cif` / `.pdb` |
| 4. Small-molecule binder | `python -m hydenovo generate --task ligand` | `model.generate_ligand_binder(...)` | Ligand `.pdb`/`.cif`, binder `L` | Protein + HETATM ligand `.cif` / `.pdb` |
| 5. DNA / RNA binder | `python -m hydenovo generate --task nucleic` | `model.generate_nucleic_binder(...)` | DNA/RNA `.pdb`/`.cif`, binder `L` | Protein + nucleic complex `.cif` / `.pdb` |
| 6. Function-guided CFG | Add `--func-term GO:... --cfg-scale 1.5` | Pass `func_terms=[...], cfg_scale=1.5` | Any generation scenario + GO/EC/IPR terms | Function-steered `.cif` / `.pdb` |
| 7. Inverse folding | `python -m hydenovo inverse-fold` | `model.inverse_fold(...)` | Backbone `.pdb`/`.cif` | Redesigned sequence & all-atom `.cif` / `.pdb` |
| 8. Partial diffusion | `python -m hydenovo partial-diffuse` | `model.partial_diffuse(...)` | Seed `.pdb`/`.cif`, `partial_fraction` or `partial_t_*` | Refined / diversified `.cif` / `.pdb` |
| 9. Function & site prediction | `predict-func` / `predict-sites` | `model.predict_function` / `model.predict_sites_v15` | `.pdb`/`.cif` (apo or holo) | Top-k GO/EC/IPR + per-residue site probabilities |
| 10. All-atom AE encode/decode | — | `model.encode(...)` / `model.decode(...)` | `.pdb`/`.cif` or Atom37 batch | 32-D latents & reconstructed Atom37 |
| 11. Multi-verifier ranking | `python -m hydenovo rank` | `dual_verifier_rank_fusion(...)` | Candidate metrics JSON | RRF-ranked candidate list |

All generated target-conditioned structures (PPI, motif, ligand, nucleic, inverse folding, partial diffusion) are automatically aligned back into the input structure's original coordinate frame.

---

## Shared Model Loading

```python
import torch
from hydenovo import HyDeNovoModel

model = HyDeNovoModel.from_pretrained(
    "weights",
    device="cuda",               # or "cpu"
    dtype=torch.bfloat16,        # pass None on CPU
    fuse_projections=True,       # default: zero-loss fused projections
    compile=False,               # set True for ~2.1x-2.4x faster repeated GPU sampling
)
```

---

## 1. De Novo Protein Monomer Design

Generate joint backbone, side-chain coordinates, and amino-acid sequence for an arbitrary chain length `L`.

**CLI:**

```bash
python -m hydenovo generate \
  --task monomer \
  --length 150 \
  --num-samples 4 \
  --seed 42 \
  --out outputs/monomers
```

**Python:**

```python
designs = model.generate_monomer(
    length=150,
    num_samples=4,
    seed=42,
    output_dir="outputs/monomers",
    format="cif",                # "cif" or "pdb"
)
for d in designs:
    print(d["example_id"], d["output_path"], d["sequence"])
```

To fix specific positions while designing the rest, pass `fixed_sequence` using `X` or `-` at unconstrained positions (e.g., `fixed_sequence="M" + "X" * 149`).

---

## 2. Protein–Protein Interface (PPI) Binder Design

Design a de novo protein binder against one or more target protein chains. Supports both **all-atom target conditioning** (default, fixing target side chains) and **backbone-only conditioning** (`backbone_only=True`, fixing target `N/CA/C/O`), plus optional residue hotspots.

**CLI:**

```bash
python -m hydenovo generate \
  --task ppi \
  --target target.pdb \
  --target-chains A \
  --hotspots A45,A52,A56 \
  --length 80 \
  --num-samples 4 \
  --out outputs/ppi
```

Add `--backbone-only` to condition only on the target backbone.

**Python:**

```python
designs = model.generate_ppi_binder(
    "target.pdb",
    binder_length=80,
    num_samples=4,
    target_chains=["A"],                 # None uses all protein chains in target.pdb
    hotspots=["A45", "A52", "A56"],      # optional; accepts "A45", ("A", 45), or int for single-chain target
    backbone_only=False,                 # True = backbone-only (N, CA, C, O)
    seed=42,
    output_dir="outputs/ppi",
)
print("Binder sequence:", designs[0]["binder_sequence"])
print("All chain sequences:", designs[0]["chain_sequences"])
```

---

## 3. Motif Scaffolding

Build a continuous de novo scaffold around one or more fixed structural motif segments from a reference PDB/mmCIF.

`segments` accepts either a compact contig string (`"30/A15-29/30"`) or an explicit list of tuples (`[("generate", 30), ("motif", "A", 15, 29), ("generate", 30)]`), and supports multi-segment motifs such as `"20/A10-18/15/A42-50/20"`.

**CLI:**

```bash
python -m hydenovo generate \
  --task motif \
  --target motif_ref.pdb \
  --segments "30/A15-29/30" \
  --num-samples 4 \
  --out outputs/motif
```

**Python:**

```python
designs = model.generate_motif_scaffold(
    "motif_ref.pdb",
    segments=[("generate", 30), ("motif", "A", 15, 29), ("generate", 30)],
    num_samples=4,
    fix_motif_sequence=True,     # always True when backbone_only=False
    backbone_only=False,
    seed=42,
    output_dir="outputs/motif",
)
```

---

## 4. Small-Molecule Ligand Binder Design

Design a de novo protein binding pocket around a small-molecule `HETATM` ligand. Each heavy atom of the ligand is atomized with its element, formal charge, 3D coordinates, and covalent bond graph (parsed from PDB `CONECT` records or inferred from covalent radii). Exported `.cif`/`.pdb` files contain both the designed protein and the `HETATM` ligand.

**CLI:**

```bash
python -m hydenovo generate \
  --task ligand \
  --target complex_with_lig.pdb \
  --ligand-resname ATP \
  --length 140 \
  --num-samples 4 \
  --out outputs/ligand
```

If `--ligand-resname` is omitted, HyDeNovo automatically selects the largest non-water `HETATM` ligand in the file. Pass `--target-chains A` to also retain protein chain `A` as fixed receptor context.

**Python:**

```python
designs = model.generate_ligand_binder(
    "complex_with_lig.pdb",
    binder_length=140,
    num_samples=4,
    ligand_resname="ATP",        # optional; defaults to largest non-water HETATM ligand
    ligand_chain=None,           # optional chain disambiguation
    keep_protein_chains=None,    # optional list of fixed receptor protein chains
    seed=42,
    output_dir="outputs/ligand",
)
```

---

## 5. Nucleic-Acid (DNA / RNA) Binder Design

Design a de novo protein binder against single- or double-stranded DNA (`DA/DC/DG/DT`) or RNA (`A/C/G/U`).

**CLI:**

```bash
python -m hydenovo generate \
  --task nucleic \
  --target dna_duplex.cif \
  --target-chains C,D \
  --hotspots C5,C6,D12 \
  --length 110 \
  --num-samples 4 \
  --out outputs/nucleic
```

**Python:**

```python
designs = model.generate_nucleic_binder(
    "dna_duplex.cif",
    binder_length=110,
    num_samples=4,
    target_chains=["C", "D"],    # None uses all DNA/RNA chains in the file
    hotspots=["C5", "C6", "D12"],
    backbone_only=False,
    seed=42,
    output_dir="outputs/nucleic",
)
```

---

## 6. Function-Conditioned Generation (ProDiT CFG)

Steer **any** generation scenario (monomer, PPI, motif, ligand, nucleic, inverse folding, partial diffusion) toward one or more terms from the 5,120-class GO / EC / InterPro ontology via Classifier-Free Guidance (CFG).

First search the ontology vocabulary:

```bash
python -m hydenovo vocab GO:0005524
python -m hydenovo vocab EC:2.7
python -m hydenovo vocab IPR000
```

Then pass one or more `--func-term` flags and `--cfg-scale` (recommended `1.5`):

**CLI:**

```bash
python -m hydenovo generate \
  --task monomer \
  --length 200 \
  --func-term GO:0005524 \
  --func-term EC:2.7.11.1 \
  --cfg-scale 1.5 \
  --num-samples 4 \
  --out outputs/func_cfg
```

**Python:**

```python
designs = model.generate_monomer(
    length=200,
    num_samples=4,
    func_terms=["GO:0005524", "EC:2.7.11.1"],
    cfg_scale=1.5,               # 1.0 = conditioned without CFG boost; 1.5 = recommended CFG
    output_dir="outputs/func_cfg",
)
```

---

## 7. Inverse Folding (Fixed-Backbone Sequence Design)

Redesign the amino-acid sequence and side-chain conformations on an existing protein backbone via resampled forward-marginal conditioning (`inverse_folding=True`).

**CLI:**

```bash
python -m hydenovo inverse-fold \
  --input backbone.pdb \
  --num-samples 8 \
  --out outputs/invfold
```

**Python:**

```python
designs = model.inverse_fold(
    "backbone.pdb",
    num_samples=8,
    chains=["A"],                # optional chain filter
    fixed_sequence=None,         # optional 1-letter mask ('X' for redesigned positions)
    seed=42,
    output_dir="outputs/invfold",
)
```

---

## 8. Partial Diffusion Refinement & Diversification

Perturb an existing all-atom structure to an intermediate diffusion time and denoise back to `t = 1.0` to generate structural/sequence variants around a starting fold.

Control perturbation strength either with `partial_fraction` (fraction of the trajectory denoised, e.g., `0.3` = gentle local refinement, `0.6` = larger conformational diversity) or with explicit `(partial_t_backbone, partial_t_latent)` values in `[0, 1)`.

**CLI:**

```bash
python -m hydenovo partial-diffuse \
  --input seed_protein.cif \
  --partial-fraction 0.4 \
  --num-samples 4 \
  --out outputs/partial
```

**Python:**

```python
# Option A: fraction of the 60-step trajectory
variants = model.partial_diffuse(
    "seed_protein.cif",
    num_samples=4,
    partial_fraction=0.4,
    seed=42,
    output_dir="outputs/partial",
)

# Option B: decoupled backbone vs. local-latent noise levels
variants = model.partial_diffuse(
    "seed_protein.cif",
    num_samples=4,
    partial_t_backbone=0.7,      # closer to 1.0 preserves backbone more strongly
    partial_t_latent=0.4,        # lower value diversifies sequence & side chains more
    seed=42,
    output_dir="outputs/partial_custom",
)
```

---

## 9. Zero-Shot Function Prediction & Apo/Holo Site Localization

### 9a. Single-Pass GO / EC / InterPro + 4-Channel Site Prediction

**CLI:**

```bash
python -m hydenovo predict-func --input query.cif --top-k 20
```

**Python:**

```python
pred = model.predict_function("query.cif", top_k=20)
print("Top functional annotations:", pred["top_terms"][0][:10])
# pred["probs"]: [1, 5120] probabilities over GO/EC/InterPro
# pred["site_probs"]: [1, L, 4] for ("ppi_interface", "ligand_pocket", "nucleic_binding", "metal_or_catalytic")
```

### 9b. Apo-Robust Binding-Site Localization (`SiteHead-v1.5`)

When `weights/sitehead_v15_unified.safetensors` is present, `HyDeNovoModel.from_pretrained` loads it automatically. During `predict_sites_v15`, only the 28.5M-parameter side branch is swapped in and restored upon exit, leaving the generative trunk bit-exact (`max_abs_diff == 0.0`).

**CLI:**

```bash
python -m hydenovo predict-sites --input apo_protein.pdb --top-k 15
```

**Python:**

```python
import torch

logits = model.predict_sites_v15("apo_protein.pdb")   # [1, L, 3]: (ppi_interface, ligand_pocket, nucleic_binding)
probs = torch.sigmoid(logits[0])                      # [L, 3]

# Optional bit-exact trunk verification:
assert model.site_head.verify_bit_exact(model.proteina)["max_abs_diff"] == 0.0
```

---

## 10. Bio-VA-VAE All-Atom Encode / Decode

Directly compress an all-atom structure into 32-D per-residue Bio-VA-VAE latents and decode back to Atom37 coordinates and residue identities:

```python
from hydenovo import read_protein_structure, write_mmcif

batch = read_protein_structure("query.cif", center=True, device="cuda")
enc = model.encode(batch)                  # {"z_latent": [1, L, 32], "mean": ..., "log_scale": ...}
dec = model.decode(batch, enc["z_latent"]) # {"coors_nm": [1, L, 37, 3], "residue_type": [1, L], "atom_mask": [1, L, 37]}

write_mmcif(
    "reconstructed.cif",
    dec["coors_nm"][0] * 10.0,             # convert nm -> Angstrom
    dec["residue_type"][0],
    dec["atom_mask"][0],
)
```

---

## 11. Multi-Verifier Candidate Ranking (Test-Time Scaling)

Combine orthogonal structure/interface verifiers (e.g., Boltz-2 `ipTM` and AF2 `iPAE`) with Reciprocal Rank Fusion and disagreement penalties to filter single-oracle false positives.

**CLI:**

```bash
python -m hydenovo rank \
  --input candidates.json \
  --verifier b2_iptm:max:1.0 \
  --verifier af2_ipae:min:1.0 \
  --rrf-k 10 \
  --disagreement-penalty 0.25 \
  --out ranked.json
```

**Python:**

```python
from hydenovo import VerifierSpec, dual_verifier_rank_fusion

candidates = [
    {"id": "d0", "b2_iptm": 0.86, "af2_ipae": 4.2, "seq_entropy": 2.8, "has_severe_clash": False},
    {"id": "d1", "b2_iptm": 0.92, "af2_ipae": 19.5, "seq_entropy": 2.7, "has_severe_clash": False},
]
ranked = dual_verifier_rank_fusion(
    candidates,
    [
        VerifierSpec("b2_iptm", higher_is_better=True),
        VerifierSpec("af2_ipae", higher_is_better=False),
    ],
)
```

---

## 12. Performance & Memory Options

- **Default quality schedule**: 60 denoising steps with `tail_steps=16` and multi-depth recycling (`n_recycle_schedule` from `weights/config.json`).
- **Faster repeated GPU generation (`2.0x–2.4x` speedup)**: pass `compile=True` (or `--compile` on CLI). The first call per sequence length triggers a one-time `torch.compile` warmup; subsequent batches reuse the compiled kernels.
- **Lower VRAM**: pass `ae_dtype=torch.bfloat16` to halve Bio-VA-VAE parameter memory (~514 MB vs ~1,028 MB), or `ae_decoder_int8=True` (Hopper / Ada / Ampere CUDA + Triton) for real INT8 W8A8 decoder weights.
- **Custom step budget**: override `nsteps=30` (e.g., for fast exploratory sweeps) or pass an explicit `n_recycle_schedule=[[30, 1]]`.
- **Advanced custom batches**: use `make_monomer_batch`, `make_ppi_batch`, `make_motif_batch`, `make_ligand_binder_batch`, or `make_nucleic_binder_batch` to build a tensor dict, customize any conditioning channel (`C_HOT`, `C_SEC`, `C_RAS`, etc.), and pass it to `model.sample_batch(batch)`.

For H20 latency, memory, and parity measurements, see [EFFICIENCY.md](EFFICIENCY.md).
