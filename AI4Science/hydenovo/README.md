<h1 align="center">HyDeNovo-1.0</h1>

<p align="center">
  <strong>Hyra Team</strong> · Tencent Hunyuan<br>
  <a href="HyDeNovo_Technical_Report.pdf">Report (PDF)</a> ·
  <a href="MODEL_CARD.md">Model card</a> ·
  <a href="BENCHMARKS.md">Benchmarks</a>
</p>

HyDeNovo-1.0 is a general-purpose model for biomolecular design. It jointly generates protein sequences and all-atom structures, from single proteins to complexes with other proteins, small molecules or DNA.

## Computational benchmark

HyDeNovo-1.0 produced at least one passing design in **167 of 168 target conditions**. We evaluated 33,600 designs per method on the RFD4-Proteina benchmark, with 200 attempts per condition.

<picture>
  <source media="(max-width: 720px)" srcset="docs/benchmark-compact.svg">
  <img width="100%" src="docs/benchmark-overview.svg" alt="Computational pass rates for HyDeNovo-1.0 and RFD4-Proteina High. The largest gains were at protein interfaces, with pass rates of 32.0% versus 19.3% for backbone inputs and 29.2% versus 16.9% for all-atom inputs.">
</picture>

<sub>Strict and DISCO use the same ligand designs. DNA results cover three duplexes. <a href="BENCHMARKS.md#paired-differences">Statistical comparisons</a></sub>

Pass rates measure agreement with predicted structures. Binding, selectivity and catalytic activity require experimental validation.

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

<details>
<summary>License and acknowledgements</summary>

The software is available under the [MIT license](LICENSE) and includes [RFD4-Proteina components](THIRD_PARTY_LICENSES/RFD4_PROTEINA_BSD3.txt) from the University of Washington Institute for Protein Design. The report uses the Hunyuan-MT template. [Third-party data](BENCHMARKS.md#sources) retain their original terms.

</details>
