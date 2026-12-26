# Checkpoints

All inference weights for HyDeNovo-1.0 are distributed as sanitized `safetensors` and JSON files (no pickle, no external paths) under `weights/`.

## 1. Release Files (`weights/`)

These 5 files are everything `HyDeNovoModel.from_pretrained("weights")` loads:

| File | Size | SHA-256 | Contents |
|---|---:|---|---|
| `flow.safetensors` | 427,642,952 B | `acb2e545e3c0b3f753223c6dd3ad1315ed7d9cfb2477ad460ab24358c7ce921f` | **NM2-PairFormer flow trunk** (591 BF16 tensors, 213,784,564 parameters) |
| `bio_vavae.safetensors` | 1,028,787,908 B | `02c44c2f3e0334d642c100ff8ad94f5e75438b61847eabda0ff56cd52582b310` | **Bio-VA-VAE all-atom encoder/decoder** (699 FP32 tensors, 257,174,161 parameters) |
| `sitehead_v15_unified.safetensors` | 57,106,032 B | `2cedd80c7544114dfafb4ca6e32d6c294cc034c271cb6ba1ff9fe7c12669f458` | **SiteHead-v1.5 zero-regression side branch** (80 BF16 tensors, 28,548,100 parameters) |
| `config.json` | 8,062 B | `46ebcc54151644426d3137f470c2f5fc1516ba3af4c20c71709d51fe795f76bf` | Architecture specification and default 60-step sampling schedule (`tail_steps=16`, `local_latents.p=1.75`, `tsr 4/12`) |
| `func_vocab.json` | 126,480 B | `6e6d45a7f77e35506954403f7208e21f7c139e0fe83c1d1609224f8ae8dcf816` | 5,120-class GO / EC / InterPro ontology vocabulary |

Total core model parameters: **470,958,725** (`213,784,564` flow + `257,174,161` Bio-VA-VAE), plus the optional **28,548,100**-parameter `SiteHead-v1.5` side branch (swapped in only during `predict_sites_v15`, restoring the trunk bit-exact with `max_abs_diff == 0.0`).

## 2. Download & Verification

```bash
bash weights/download.sh                   # downloads the 3 safetensors from GitHub Release `hydenovo-weights` and checks SHA-256
(cd weights && sha256sum -c sha256sums.txt) # verify all 5 files locally
python -m hydenovo info                    # print architecture & local weight status
```

`weights/download.sh` enforces exact SHA-256 verification for `flow.safetensors`, `bio_vavae.safetensors`, and `sitehead_v15_unified.safetensors` and aborts on any mismatch.
