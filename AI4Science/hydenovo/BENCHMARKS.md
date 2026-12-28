# HyDeNovo-1.0 benchmark results

[Overview](README.md) · [Model card](MODEL_CARD.md) · [Data tables](#data-tables)

## Community benchmark

HyDeNovo-1.0 produced at least one passing design in **167 of 168 target conditions**. We evaluated 200 designs per condition using AlphaFold 3 (AF3). The 33,600 attempts include 133 with incomplete scores, which counted as failures. The only condition without a passing design was a catalytic motif.

The [technical report](HyDeNovo_Technical_Report.pdf) compares one-shot generation, search and optimization across methods (Table 2 and Figures 3–4). **RFD4-Proteina High** is the only other one-shot setting in Table 2 with results for both protein inputs. The comparisons below match the number of attempts per target. Computational costs differed.

### Pass rates and coverage

The AF3-based computational pass rate is the fraction of all attempts that met the task criteria. Each cell shows **passes (rate)** and **target coverage**. Coverage counts targets with at least one pass.

| Task and condition | Attempts per method | HyDeNovo-1.0 | RFD4-Proteina High |
| --- | ---: | ---: | ---: |
| Protein interface · backbone input | 4,800 | 1,534 (32.0%) · 24/24 | 926 (19.3%) · 22/24 |
| Protein interface · all-atom input | 4,800 | 1,402 (29.2%) · 24/24 | 813 (16.9%) · 21/24 |
| Ligand pocket · strict | 15,400 | 4,748 (30.8%) · 77/77 | 5,280 (34.3%) · 77/77 |
| Ligand pocket · DISCO | 15,400 | 11,202 (72.7%) · 77/77 | 9,959 (64.7%) · 77/77 |
| Catalytic scaffold · fixed ligands | 7,400 | 1,112 (15.0%) · 36/37 | 1,087 (14.7%) · 35/37 |
| Duplex DNA · unfixed | 600 | 18 (3.0%) · 3/3 | 21 (3.5%) · 3/3 |
| Duplex DNA · fixed | 600 | 12 (2.0%) · 3/3 | 13 (2.2%) · 3/3 |

**Counting conditions.** The 24 protein targets and three DNA duplexes each contribute two input conditions. The 77 pocket tasks and 37 catalytic motifs each contribute one. Counting each design once gives 168 conditions and 33,600 attempts per method.

**Protein interfaces.** Backbone and all-atom describe the target supplied to the model. Both tests measure the designed partner’s backbone displacement after target alignment. For each input type, HyDeNovo-1.0 had more passes than RFD4-Proteina High on 19 targets and fewer on five. With all-atom input, HyDeNovo-1.0 achieved a pass rate of 29.2%, compared with 9.9% for BindCraft, 4.8% for BoltzGen, 4.5% for Proteina-Complexa and 3.6% for RFdiffusion3 (Table A4).

**Ligand pockets.** Both methods used **unfixed ligand coordinates** for all 65 single-ligand and 12 multi-ligand tasks. Each input specified the ligand identities and left the coordinates free. Strict and DISCO are two scoring rules for the same 15,400 designs per method. Both assess protein backbone agreement. The strict test also assesses individual ligand atoms and AF3 confidence, whereas DISCO measures ligand-centre displacement. Of the HyDeNovo-1.0 designs, 4,496 passed both tests, 252 passed only the strict test and 6,706 passed only DISCO.

**Catalytic scaffolds and DNA.** The Mechanism and Catalytic Site Atlas (M-CSA) comparison uses **fixed ligand coordinates** and records clashes separately. The DNA conditions differ in whether duplex coordinates were fixed. With only three duplexes, both DNA comparisons are descriptive.

## Paired differences

Each difference is the HyDeNovo-1.0 pass rate minus the RFD4-Proteina High pass rate, in percentage points. The calculations use unrounded counts. The intervals describe variation across paired targets. Positive differences favour HyDeNovo-1.0.

| Comparison | Paired targets | Difference (pp) | 95% paired interval (pp) | Holm-adjusted *P* |
| --- | ---: | ---: | ---: | ---: |
| Protein interface · backbone input | 24 | +12.7 | +6.3 to +19.3 | 0.0038 |
| Protein interface · all-atom input | 24 | +12.3 | +6.2 to +19.1 | 0.0038 |
| Ligand pocket · strict | 77 | −3.5 | −6.5 to −0.3 | 0.2114 |
| Ligand pocket · DISCO | 77 | +8.1 | +4.5 to +11.5 | 0.0038 |
| Catalytic scaffold · fixed ligands | 37 | +0.3 | −2.0 to +2.8 | 0.8013 |

The report uses 10,000 paired bootstrap samples for each comparison, keeping all attempts for a target together. The 95% intervals are pointwise. Holm correction applies to the *P* values across all 19 comparisons in Table A4, including the five shown here.

Both protein comparisons and the DISCO comparison met the adjusted 0.05 significance threshold. For the strict ligand test, the pointwise interval excludes zero, but the adjusted *P* value is 0.2114. The catalytic scaffold difference was also inconclusive after adjustment.

## Separate evaluations

The following results describe additional cohorts outside the 33,600-attempt benchmark.

### Monomers

Across eight lengths from 100 to 800 residues, 135 of 192 HyDeNovo-1.0 designs passed the structural test (70.3%). Each length contributed 24 designs. At 800 residues, 13 of 24 passed (54.2%). See Figure 3d and Table A15.

### Temporal holdout

This panel covers 30 protein targets and 30 ligands released from February 2025 onwards, with six attempts per target. In this panel, backbone and all-atom refer to two ways of **scoring the same protein designs**. The protein targets were supplied as backbones throughout. The two ligand rows also share a cohort.

| Scoring criterion | HyDeNovo-1.0 passes | Targets with a pass |
| --- | ---: | ---: |
| Protein interface · backbone RMSD | 82/180 (45.6%) | 20/30 |
| Protein interface · all-atom RMSD | 80/180 (44.4%) | 20/30 |
| Ligand pocket · strict | 51/180 (28.3%) | 20/30 |
| Ligand pocket · DISCO | 137/180 (76.1%) | 27/30 |

The denominator includes attempts for three ligands missing from the AF3 chemical dictionary used in this evaluation. See Tables 3 and A16 for coverage and sensitivity analyses.

## Data tables

- [Pass counts and coverage](docs/benchmark-results.csv) contains one row per method and scoring condition. The two ligand rows per method share a cohort.
- [Paired comparisons](docs/paired-comparisons.csv) contains the five comparisons with RFD4-Proteina High shown above. The differences and interval limits are in percentage points.
- [Benchmark chart](docs/benchmark-overview.svg) displays the seven pass-rate comparisons.

Both CSV files use the final column, `ligand_coordinates`, to identify the ligand input setting. This field is empty for protein and DNA targets. The CSV files report percentages to one decimal place. The paired differences and intervals use percentage points (pp). The adjusted probabilities refer to the full set of 19 comparisons.

## Sources

- Hyra Team. [*HyDeNovo-1.0 Technical Report*](HyDeNovo_Technical_Report.pdf). 22 December 2026. Table 2 and Figures 3–4 give the primary results. Table A4 reports paired comparisons. Appendix O.1 describes the input conditions and scoring criteria. Tables A75 and A77 document target verification and target-level counts.
- Corley et al. *Biomolecular design through latent reasoning with RFD4-Proteina*. [Benchmark explorer](https://rfd4-proteina.org/leaderboard.html) and [reference data](https://rfd4-proteina.org/benchmarks/data.json). This comparison uses the snapshot dated 21 October 2026.
