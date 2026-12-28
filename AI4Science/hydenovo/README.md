<h1 align="center">HyDeNovo-1.0</h1>

<p align="center">
  <strong>Hyra Team</strong> · Tencent Hunyuan<br>
  <a href="HyDeNovo_Technical_Report.pdf">Report (PDF)</a> ·
  <a href="MODEL_CARD.md">Model card</a> ·
  <a href="BENCHMARKS.md">Benchmarks</a>
</p>

HyDeNovo-1.0 is a general-purpose model for biomolecular design. It jointly generates protein sequences and all-atom structures, from single proteins to complexes with other proteins, small molecules or DNA.

## Computational benchmark

We evaluated 33,600 HyDeNovo-1.0 designs using AlphaFold 3 (AF3). Each target condition contributed 200 attempts. At least one design passed in **167 of 168 conditions**. HyDeNovo-1.0 covered all 24 protein targets with both backbone and all-atom inputs.

<picture>
  <source media="(max-width: 720px)" srcset="docs/benchmark-compact.svg">
  <img width="100%" src="docs/benchmark-overview.svg" alt="AF3 pass rates for HyDeNovo-1.0 and RFD4-Proteina High. With backbone inputs, 32.0% and 19.3% passed. With all-atom inputs, 29.2% and 16.9% passed.">
</picture>

<sub>Strict and DISCO score the same 15,400 designs per method. DNA results cover three duplexes. <a href="BENCHMARKS.md#paired-differences">Statistical comparisons</a></sub>

AF3 pass rates measure how often a design met its task’s computational criteria. Binding, selectivity and catalytic activity require experimental validation.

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
