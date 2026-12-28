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

Training combined synthetic and distilled examples with experimental structures from the Protein Data Bank and PLINDER. The molecular tokenizer learns to represent residue identity and geometry. The generator learns to model their joint distribution. Both rounds of preference training used direct preference optimization adapted to flow matching (Flow-DPO). The second round, multimodal preference training (MPT), compared designs within the same molecular context across 126 tasks.

We compared HyDeNovo-1.0 with the model after the first round (No MPT), keeping the decoder fixed. MPT increased the ligand pass rate under DISCO by 4.1 percentage points and decreased the catalytic scaffold pass rate by 2.1 points. For monomers, more passing designs fell outside the all-α class even as the overall pass rate declined. The report describes these trade-offs in Section 4 and Tables 10 and A79.

## Intended use

HyDeNovo-1.0 supports computational studies of how molecular context, sequence and three-dimensional structure relate to one another. Its outputs are hypotheses for scientific evaluation. Researchers can use the reported benchmarks to compare structural agreement, coverage and diversity under specified evaluation conditions.

## Evaluation

We evaluated 33,600 designs using AlphaFold 3 (AF3). Each of the 168 target conditions contributed 200 attempts. A condition pairs a target with a specified input. At least one design passed in **167 of 168 conditions**.

- **Protein interfaces.** HyDeNovo-1.0 covered all 24 targets with both input types. Pass rates were 32.0% with backbone input and 29.2% with all-atom input. Both tests scored the designed partner’s backbone.
- **Ligand pockets.** The 77 tasks specified ligand identities and left their coordinates unfixed. The strict and DISCO tests scored the same 15,400 designs. Pass rates were 30.8% and 72.7%, respectively. Each test identified at least one passing design for every target.
- **Catalytic scaffolds and DNA.** With fixed ligand coordinates, HyDeNovo-1.0 covered 36 of 37 catalytic motifs. All three DNA duplexes had a passing design under each input condition, although individual pass rates were low.
- **Monomers.** In a separate evaluation across eight lengths, 135 of 192 designs passed (70.3%).

The [benchmark tables](BENCHMARKS.md) distinguish the primary comparison from separate evaluations of monomers and recently released targets. The training and evaluation evidence is described in Sections 2–4 and the supplementary methods of the technical report.

## Limitations and responsible interpretation

**Structural agreement and function.** Agreement with a predicted structure does not establish binding affinity, specificity, catalytic turnover, stability or safety. A passing design can still contain local geometric defects. The evidence reported here is insufficient for clinical or therapeutic decisions.

**Coverage and generalization.** One passing design in 200 attempts is sufficient for target coverage. The probability of success on an individual attempt can still be low. The temporal evaluation filters targets for similarity to training data, but related folds may remain. Targets withheld from preference training may have appeared in pretraining.

**Dependence on predictors.** Some predictors, including AF3, contributed to the training preferences. Some cross-predictor analyses used designs that had already passed AF3 screening. Those results describe selected samples and do not provide an independent estimate for every generated design.

**Uneven performance.** On the nanobody panel, none of 160 HyDeNovo-1.0 designs met the strict joint criteria for placement and confidence. Five met the relaxed criteria (Figure 8d and Table A20). Structural clustering measures diversity within a sample and cannot establish that a fold is novel.

## Sources and terms

Hyra Team. [*HyDeNovo-1.0 Technical Report*](HyDeNovo_Technical_Report.pdf). 22 December 2026. See Figure 1 for the model overview, Figure 2 for the architecture, Table 2 for the community benchmark and Section 6 for the discussion.

The [repository license](LICENSE) covers the software. Consult the respective providers for terms governing third-party materials.
