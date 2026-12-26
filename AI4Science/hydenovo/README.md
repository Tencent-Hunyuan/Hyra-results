# HyDeNovo-1.0

**Hyra Team** · [Model card](MODEL_CARD.md) · [Benchmark results](BENCHMARKS.md) · [Data tables](BENCHMARKS.md#data-tables) · [Usage guide](docs/USAGE.md) · [Checkpoints](docs/CHECKPOINTS.md) · [Efficiency](docs/EFFICIENCY.md)

HyDeNovo-1.0 is a general-purpose biomolecular design model that generates protein sequences and all-atom structures together. It can generate a protein from its length alone, build a scaffold around a catalytic motif or design interfaces with proteins, small molecules and DNA.

A shared representation links each residue’s identity and local geometry to its position in the protein. The model updates these properties together, so the sequence can change as the fold takes shape. During multimodal preference training, it learns from comparisons between designs for the same molecular context.

## Benchmark highlights

At **200 attempts per target condition**, HyDeNovo-1.0 produced at least one design that met the computational criteria in **167 of 168 conditions** across 33,600 attempts.

The largest gains over RFD4-Proteina High occurred at protein interfaces. With the target backbone as input, 32.0% of HyDeNovo-1.0 designs passed, compared with 19.3% for High. With all-atom input, the corresponding rates were 29.2% and 16.9%. HyDeNovo-1.0 covered all 24 protein targets and had a higher pass rate on 19 of 24 targets in each comparison.

![Computational pass rates for HyDeNovo-1.0 and RFD4-Proteina High across protein interfaces, ligand pockets, catalytic scaffolds and duplex DNA. Exact counts and percentages are in the benchmark results.](docs/benchmark-overview.svg)

For ligand pockets, the comparison depended on the scoring criterion. HyDeNovo-1.0 had a higher pass rate under DISCO. The difference under the strict criterion was inconclusive after correction for multiple comparisons. The [benchmark results](BENCHMARKS.md) give counts, paired intervals and adjusted *P* values.

These tests measure structural agreement with computational predictions. Binding, selectivity and catalytic activity require experimental validation.

## Installation & Quick Start

HyDeNovo-1.0 runs standalone on Python 3.10+ with `torch>=2.4`, `safetensors`, `numpy`, and `pyyaml`. The release weights (471M core parameters + optional 28.5M `SiteHead-v1.5` side branch, ~1.5 GB total) are hosted on this repository's GitHub Releases (`hydenovo-weights`):

```bash
git clone https://github.com/Tencent-Hunyuan/Hyra-results.git
cd Hyra-results/AI4Science/hydenovo
bash weights/download.sh      # downloads flow, bio_vavae, and sitehead_v15_unified + verifies SHA-256
pip install -e .
python -m hydenovo info
```

See the [usage guide](docs/USAGE.md) for all 11 inference scenarios (monomer, PPI binder, motif scaffolding, small-molecule ligand binder, DNA/RNA binder, function-guided CFG, inverse folding, partial diffusion, function & site prediction, Bio-VA-VAE encode/decode, and multi-verifier ranking), [checkpoints](docs/CHECKPOINTS.md) for file manifests, and [efficiency notes](docs/EFFICIENCY.md) for `torch.compile` and INT8 W8A8 decoder options.

## Citation

Hyra Team. *HyDeNovo-1.0 Technical Report*. 22 December 2026.

~~~bibtex
@misc{hyra2026hydenovo,
  author      = {{Hyra Team}},
  title       = {{HyDeNovo-1.0} Technical Report},
  howpublished = {Technical report, 22 December 2026},
  year        = {2026},
  month       = dec
}
~~~

## License and acknowledgements

See the [MIT license](LICENSE) for the repository software. Third-party software, datasets and reference results are subject to their respective terms.

The project builds on components of RFD4-Proteina from the University of Washington Institute for Protein Design (BSD-3-Clause). The report uses the Hunyuan-MT technical report template. The [benchmark notes](BENCHMARKS.md#sources) identify the public reference data.
