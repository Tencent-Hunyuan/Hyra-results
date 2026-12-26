# HyDeNovo-1.0 model card

[Overview](README.md) · [Benchmark results](BENCHMARKS.md)

| Field | Description |
| --- | --- |
| Developer | Hyra Team, Tencent Hunyuan |
| Model version | HyDeNovo-1.0 |
| Reference | [*HyDeNovo-1.0 Technical Report*](HyDeNovo_Technical_Report.pdf), 22 December 2026 |
| Model type | Generative model for joint protein sequence and structure design |
| Intended audience | Researchers in computational structural biology and biomolecular design |
| Evidence | Computational benchmarks, structural comparisons and ablation studies |

## Scope

HyDeNovo-1.0 represents each amino acid by its position and a compact description of its identity and local geometry. A generative flow updates both, and a decoder recovers the protein sequence and atomic coordinates.

The model designs proteins under constraints ranging from chain length to a specified molecular environment. The report evaluates monomers, protein interfaces, small-molecule pockets, catalytic scaffolds and protein–DNA interfaces. For small molecules and DNA, the model designs the protein partner.

## Training data and learning objectives

Training combined synthetic and distilled examples with experimental structures from the Protein Data Bank and PLINDER. The molecular tokenizer learns to represent residue identity and geometry. The generator learns to model their joint distribution. Multimodal preference training compares designs within the same molecular context across tasks.

With the architecture and decoder held fixed, multimodal preference training increased the ligand pass rate under DISCO by 4.1 percentage points and decreased the catalytic scaffold pass rate by 2.1 points. For monomers, more passing designs fell outside the all-α class even as the overall pass rate declined. The report describes these trade-offs in Section 4 and Tables 10 and A79.

## Intended use

HyDeNovo-1.0 supports computational studies of how molecular context, sequence and three-dimensional structure relate to one another. Its outputs are hypotheses for scientific evaluation. Researchers can use the reported benchmarks to compare structural agreement, coverage and diversity under specified evaluation conditions.

## Evaluation

The community benchmark comprises 33,600 attempts across 168 target conditions. A condition pairs a molecular target with a particular input specification. The report compares methods at 200 attempts per condition and uses AlphaFold 3 predictions to assess structural agreement.

- **Protein interfaces.** HyDeNovo-1.0 covered 24 of 24 targets with each input type. Its mean pass rate exceeded RFD4-Proteina High by 12.7 percentage points with backbone input and 12.3 points with all-atom input.
- **Small molecules.** All 77 ligands had at least one passing design under each criterion. The strict and DISCO criteria measure different aspects of pocket geometry and can classify the same design differently.
- **Other tasks.** At least one design passed for 36 of 37 catalytic motifs. The DNA evaluation covered only three duplexes. In a separate monomer evaluation, 135 of 192 designs passed across eight lengths.

The [benchmark tables](BENCHMARKS.md) distinguish the primary comparison from separate evaluations of monomers and recently released targets. The training and evaluation evidence is described in Sections 2–4 and the supplementary methods of the technical report.

## Limitations and responsible interpretation

**Structural agreement and function.** Agreement with a predicted structure does not establish binding affinity, specificity, catalytic turnover, stability or safety. A passing design can still contain local geometric defects. The evidence reported here is insufficient for clinical or therapeutic decisions.

**Coverage and generalization.** One passing design in 200 attempts is sufficient for target coverage. The probability of success on an individual attempt can still be low. The temporal evaluation filters targets for similarity to training data, but related folds may remain. Targets withheld from preference training may have appeared in pretraining.

**Dependence on predictors.** Some secondary predictors contributed to the training preferences. Some cross-predictor analyses used designs that had already passed AlphaFold 3 screening. Those results describe selected samples and do not provide an independent estimate for every generated design.

**Uneven performance.** On the reported nanobody panel, no design met the joint criteria for placement and confidence. DNA pass rates were low under both input conditions. Structural clustering measures diversity within a sample and cannot establish that a fold is novel.

## Sources and terms

Hyra Team. [*HyDeNovo-1.0 Technical Report*](HyDeNovo_Technical_Report.pdf). 22 December 2026. See Figure 2 for the model overview, Table 2 for the community benchmark and Section 6 for the discussion.

The [repository license](LICENSE) covers the software. Consult the respective providers for terms governing third-party materials.
