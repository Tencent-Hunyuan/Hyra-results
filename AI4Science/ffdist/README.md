# FFDist

**Fast and Formally Verified Distance Determination for Quantum Codes and Circuits**

> Companion code release for the manuscript *Fast and Formally Verified Distance Determination for Quantum Codes and Circuits* (paper link forthcoming).
>
> **Upgrade over [`hyqec`](../hyqec/)**: `FFDist` is the next-generation successor to `AI4Science/hyqec/`. Where `hyqec` focused on static stabilizer codes with SAT/DRAT and an independent Python/C branch-and-bound checker, `FFDist` unifies **static non-CSS/CSS stabilizer codes**, **noisy multi-round quantum circuits** (memories, lattice surgery, logical measurements, and distributed protocols), and **classical LDPC codes** (including certified puncturing) into a single binary check-and-observable matrix framework, introduces **project-and-lift** two-stage circuit search, and backs lower bounds with **Lean 4 formally verified executable checkers** (217 standalone `leanchecker`-verified modules, supporting bounded-memory streaming up to petabyte traces).

## Highlights

- **181 Lean-certified stabilizer codes**, pushing machine-verified exact non-CSS Pauli distances up to `[[452,115,18]]`, `[[485,97,25]]` (1.614 PB GPU-streamed trace), `[[488,123,22]]`, and `[[568,143,22]]`.
- **Quantum memory schedule optimization**: CNOT reordering raises the 12-round `[[144,12,12]]` gross-code memory circuit distance from **10 to 11** (proved strictly optimal across all 936 schedules via a Lean-verified endpoint-hook bound), and streamed Lean checking certifies exact distance **16** for the 18-round `[[288,12,18]]` two-gross memory.
- **Fault-tolerant operations beyond memories**: internal CNOT reordering raises a gross-code logical-$X$ measurement from distance **9 to 10** at fixed depth; exact certification on distributed CNOT and logical teleportation across 90-qubit bivariate bicycle blocks uncovers overlooked weight-8 faults, tightening published heuristic bounds (9 and 10) to exact distance **8**.
- **Classical QC-LDPC codes**: 158 Lean-checked lower bounds (150 exact distances) across Tanner, 5G NR, and IEEE 802.11n/802.16e codes up to blocklength 9,984, including certified puncturing.

## What Is Included

1. **Lean 4 Checker Suite (`lean/`, package `FFDistCheckers`)** — A Mathlib-free Lean 4.32.1 / Lake workspace (52 compiled `.olean` modules) producing all seven native distance checkers (`ffdist-direct`, `ffdist-direct-q`, `ffdist-code-fast`, `ffdist-code-q`, `ffdist-pl-fast`, `ffdist-pl-q`, `ffdist-pl-compact`), dispatched via `./bin/ffdist`.
2. **Complete Lean 4 Proof Suite (`lean_proofs/`, package `FFDistProofs`)** — A self-contained Lake workspace (165 proof/specification modules) depending on `FFDistCheckers` and Mathlib `v4.32.1`, containing every soundness proof, bitmask/P6/Fast32 refinement proof, and general analytical theorem cited in the paper (Appendix B.3), verified with standalone `leanchecker` with zero `sorry`, zero `native_decide`, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
3. **C++17 / OpenMP / CUDA Search Producers (`producers/`)** — 13 CPU and 3 CUDA (`sm_90`) trace producers (outside the trusted computing base) for static stabilizer/CSS codes, direct circuits, classical LDPC codes, and two-level project-and-lift circuits.
4. **Python Adapters & Combiners (`adapters/`)** — Stim-free `demgen` backend, circuit/code matrix adapters, witness exporters, trusted run combiners, and external-archive verification entrypoints.
5. **Offline End-to-End Test Suite (`tests/fixtures/` + `scripts/run_tests.sh`)** — Compact (~704 KB) self-contained fixtures exercising all seven checkers, negative cross-format rejections, producer-to-checker roundtrips, corruption rejection, `VerifiedCore` CLI modes (`--prepare`, `--l1f`, `--cover`, `--witness`), classical `--puncture` verification, and adapter syntax/import checks.

## Prerequisites

- **Lean 4 checkers (`lean/`)**: Lean `v4.32.1` (`elan` / `lake`) and a C compiler. No Mathlib download is required to build or run the seven checker binaries. On older Linux hosts (`glibc < 2.29`) where Lean 4.32.1's bundled `clang` requires `GLIBC_2.29`, `scripts/env.sh` automatically falls back to a host compiler (`clang`/`gcc`/`cc`), or you may set `LEAN_CC=/path/to/clang` explicitly.
- **Formal proofs (`lean_proofs/`)**: Lean `v4.32.1` + Mathlib `v4.32.1` (fetched automatically by `lake` on first `make proofs`).
- **CPU producers (`producers-cpu`)**: `g++` (C++17, OpenMP) and `zlib` (`-lz`).
- **GPU producers (`producers-gpu`)**: NVIDIA CUDA Toolkit (`nvcc`, default `CUDA_ARCH=sm_90`, overridable via `make producers-gpu CUDA_ARCH=sm_80` or `NVCC_ARCH=sm_80`).
- **CLI & Adapters**: Python 3.10+ (standard library only for `./bin/ffdist`; `numpy` required for `adapters/demgen` and matrix adapters).

## Quick Start

```bash
# Build all 7 Lean 4 checkers (Mathlib-free) and all 16 C++/CUDA producers
make all

# Or build CPU producers only on machines without nvcc:
make lean producers-cpu

# Verify all 52 compiled checker modules with standalone leanchecker
make verify-lean

# Run the full offline end-to-end test suite (45 checks)
make test

# Build and verify all 165 formal proof modules (fetches Mathlib v4.32.1)
make proofs
make verify-proofs
```

## Unified Checker CLI (`./bin/ffdist`)

| Paper Mode | CLI Command | Lean Entry Root | Binary | Trace Format(s) |
| --- | --- | --- | --- | --- |
| `Direct` | `./bin/ffdist direct` | `lean/DirectMain.lean` | `ffdist-direct` | `CDLT2`, `CDLC1` |
| `Direct-Q` | `./bin/ffdist direct-q` | `lean/DirectQMain.lean` | `ffdist-direct-q` | `CIRCUIT_Q` |
| `Code-Fast` | `./bin/ffdist code-fast` | `lean/CodeFastMain.lean` | `ffdist-code-fast` | `CODE_V1` (`TL1B`) |
| `Code-Q` | `./bin/ffdist code-q` | `lean/CodeQMain.lean` | `ffdist-code-q` | `CODE_Q_FRAMED`, `TL1S` |
| `PL-Fast` | `./bin/ffdist pl-fast` | `lean/PLFastMain.lean` | `ffdist-pl-fast` | `TL2_L1`, `TL2_L2` |
| `PL-Q` | `./bin/ffdist pl-q` | `lean/PLQMain.lean` | `ffdist-pl-q` | `TL2_Q` |
| `PL-Compact` | `./bin/ffdist pl-compact` | `lean/native_runtime/Main.lean` | `ffdist-pl-compact` | `V3B1` |

Run `./bin/ffdist list` to inspect installed checker binaries.

## Repository Layout

```text
ffdist/
├── bin/ffdist              # Unified CLI dispatcher for all 7 Lean 4 checkers
├── lean/                   # Mathlib-free Lake package (FFDistCheckers, 52 modules)
├── lean_proofs/            # Complete formal proof Lake package (FFDistProofs, 165 modules)
├── producers/              # C++17 / OpenMP / CUDA search trace producers (16 binaries)
│   ├── common/             # Shared headers (gzip_reader, manifest, packing_kernel, quotient_local)
│   ├── code_cpu/           # code_bnb, code_bnb_q, code_pack_q, code_css_x
│   ├── code_gpu/           # code_gpu_server, code_gpu_worker, code_stream_q
│   ├── pl_cpu/             # pl_level1, pl_level2, pl_compact, pl_to_compact
│   └── direct_cpu/         # direct_bnb, direct_q, direct_pack_q, direct_stream_gen, direct_stream_check
├── adapters/               # Stim-free demgen backend, circuit/code adapters, combiners
├── scripts/                # env.sh, verify_lean.sh, verify_proofs.sh, run_tests.sh
├── tests/fixtures/         # Compact (~704 KB) offline fixtures for all 7 checkers
├── PAPER_MAP.md            # Crosswalk from manuscript theorems, tables, and modes to code
├── CITATION.cff            # Software citation metadata
├── LICENSE                 # Apache-2.0 License
├── NOTICE                  # Copyright and third-party dependency notice
└── Makefile                # Top-level build, verification, and test targets
```

## Paper Crosswalk

See [`PAPER_MAP.md`](PAPER_MAP.md) for the exact correspondence between every
theorem, lemma, checker mode, and experimental table in the paper and the
source files in this repository.

## Scope of Bundled Fixtures vs. Archive Adapters

- **Self-contained offline suite (`tests/fixtures/` + `make test`)**: ships compact (~704 KB) fixtures exercising all seven Lean 4 checkers, negative cross-format rejections, producer-to-checker roundtrips, `VerifiedCore` modes (`--prepare`, `--l1f`, `--cover`, `--witness`), and classical `--puncture` checks.
- **Standalone Python adapters (`adapters/`)**: `adapters/demgen/` (Stim-free DEM backend), `adapters/combiners/` (trusted run combiners, `pl_prep.py`, `witness_export.py`, `twogross_*.py`), and general scripts (`dem_algebra.py`, `generic_algebra.py`, `generic_upper.py`, `cl_companion.py`, `punct.py`, `ref_check.py`, `transfer_check.py`, `verify_generic.py`, `find_witness.py`, `new_circuit.py`, `verify_classical.py`) operate directly on user-supplied codes or circuits.
- **External certificate-archive adapters**: full experimental certificate archives (the multi-gigabyte 181-code and 29,729-circuit dataset bundles) are not shipped inside this lightweight source repository. Accordingly, archive-specific entrypoints (`adapters/verify/ffdist_frontdoor.py`, `adapters/verify/verify.py`, and dataset-pinned loaders in `adapters/scripts/{production_algebra,color_algebra,locate,verify_matrix_root}.py`) are included for full transparency/auditing of the extraction and combining logic, but their family-specific routes (e.g., `families/bb108` schedule scripts and `production/` circuit manifests) expect an external archive data root (`--data` / `$CD_DATA`) and are outside the offline reproduction scope of this source package.

## Names and Formats

For backward compatibility with archived static-code instances originating from [`hyqec`](../hyqec/) (originally developed under the working name *stabcert*), `Code-Fast` and `Code-Q` accept an optional legacy header line `stabcert-bnb-instance 1` on `.inst` files.

## Citation

```bibtex
@software{ffdist2026,
  title  = {FFDist: Fast and Formally Verified Distance Determination for Quantum Codes and Circuits},
  author = {Gao, Minbo},
  year   = {2026},
  url    = {https://github.com/Tencent-Hunyuan/Hyra-results/tree/main/AI4Science/ffdist},
}
```

See also [`CITATION.cff`](CITATION.cff).

## License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
