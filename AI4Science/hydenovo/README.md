# HyDeNovo-1.0

**Hyra Team** · Tencent Hunyuan

[Technical report (PDF)](HyDeNovo_Technical_Report.pdf) · [Model card](MODEL_CARD.md) · [Benchmarks](BENCHMARKS.md)

HyDeNovo-1.0 is a general-purpose biomolecular design model. It generates protein sequences and all-atom structures together, from individual proteins to complexes with other proteins, small molecules or DNA.

## Results

At least one design met the computational criteria in **167 of 168 target conditions**. The benchmark comprised 33,600 designs, with 200 attempts per condition.

![Computational pass rates for HyDeNovo-1.0 and RFD4-Proteina High. The largest gains were at protein interfaces.](docs/benchmark-overview.svg)

The benchmark measures structural agreement with computational predictions. Binding, selectivity and catalytic activity require experimental validation.

## Resources

[User guide](docs/USAGE.md) · [Model files](docs/CHECKPOINTS.md) · [Data tables](BENCHMARKS.md#data-tables)

<details>
<summary>Cite this report</summary>

Hyra Team. [*HyDeNovo-1.0 Technical Report*](HyDeNovo_Technical_Report.pdf). Tencent Hunyuan, 22 December 2026.

~~~bibtex
@misc{hyra2026hydenovo,
  author      = {{Hyra Team}},
  title       = {{HyDeNovo-1.0} Technical Report},
  howpublished = {Technical report, 22 December 2026},
  year        = {2026},
  month       = dec
}
~~~

</details>

---

The software is available under the [MIT license](LICENSE) and includes [RFD4-Proteina components](THIRD_PARTY_LICENSES/RFD4_PROTEINA_BSD3.txt) from the University of Washington Institute for Protein Design. The report uses the Hunyuan-MT template. [Third-party data](BENCHMARKS.md#sources) retain their original terms.
