# Fixed unweighted two-qubit stoquastic graph simulations

This Lean 4 formalization covers Theorems 1.1–1.5, Lemmas 2.3, 2.4, 2.6 and 3.3–3.6, and the resulting completeness statements for a fixed two-qubit interaction on graphs with distinct ordered edges.

The reduction from general rational transverse-field Ising instances and the StoqMA containment proof are both constructed in Lean. The completeness theorem takes the cited Bravyi–Hastings hardness result for general TIM as an explicit hypothesis, `bh`. [TIM reduction](Formal/Proof/DenseReduction.lean) · [Containment and completeness](Formal/Proof/MainContainment.lean) · [Bravyi–Hastings](https://arxiv.org/abs/1410.0703)

## Build and verify

Install [elan](https://github.com/leanprover/elan) to select the Lean version in `lean-toolchain`. From this directory, fetch the mathlib cache and build both entry points. The first build needs network access for the pinned public dependencies.

```sh
lake exe cache get
lake build Challenge Solution
```

[Challenge.lean](Challenge.lean) imports the statements and [Solution.lean](Solution.lean) imports their proofs. The two entry points share model definitions. The Challenge deliberately uses `sorry` for the expected statements. The [Comparator manifest](comparator.json) names all 1,260 Challenge theorems and permits `propext`, `Quot.sound`, and `Classical.choice`.

To reproduce the comparison, build the pinned Comparator and its matching exporter in a sibling directory. The project uses Lean `4.35.0-rc3` and mathlib commit `16efc2c756299924184fe015f6384ad6538d42c7`. [Lean toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json)

```sh
git clone https://github.com/leanprover/comparator.git ../comparator
export COMPARATOR_CHECKOUT="$(cd ../comparator && pwd)"
git -C "$COMPARATOR_CHECKOUT" checkout --detach fd5d5bcf14177b187f66d4502071268d877887c3
(cd "$COMPARATOR_CHECKOUT" && lake build comparator lean4export/lean4export)
```

On Linux, install `landrun` and follow the upstream sandbox setup. With `landrun` in the path, run the project verifier from this directory. [Upstream instructions](https://github.com/leanprover/comparator/tree/fd5d5bcf14177b187f66d4502071268d877887c3)

```sh
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty \
  -E PATH="$PATH" -E COMPARATOR_CHECKOUT="$COMPARATOR_CHECKOUT" \
  --working-directory="$PWD" -- ./verify.sh
```

For a local macOS replay, run the same checker with the upstream macOS-compatible adapter. This executes the statement and axiom checks and the default Lean kernel replay without Linux process isolation.

```sh
COMPARATOR_LANDRUN="$COMPARATOR_CHECKOUT/scripts/fake-landrun.sh" ./verify.sh
```

## Release verification

On 2026-12-02, both entry points built on macOS from an empty project build directory using the pinned mathlib cache. The upstream Comparator completed with exit code 0 on all 1,260 named theorems using its macOS adapter. Every Challenge theorem appears in the manifest. The verified source files, configuration, and executable script were compared byte for byte with this release.

```text
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

SHA-256 of the verified [Comparator manifest](comparator.json) is `dac321a4b2d847c0ed4f910f56d82319bf95b86c1f71751b36aea08553287165`.

## Paper-to-proof index

Theorem names below are searchable within the linked modules. Some paper statements combine separate results on energy, encoding length, and the running time of the reduction.

| Paper | Result | Main Lean declarations and supporting proofs |
|---|---|---|
| Theorem 1.1 | Reduction to weighted A and ZZ, rational offset, energy error at most g/8, and output gap at least 3g/4 | [positive_weight_many_one](Formal/Proof/PositiveManyOne.lean) · [longitudinal-field elimination](Formal/Proof/Longitudinal.lean) · [transverse system](Formal/Proof/TransverseSystem.lean) · [general TIM reduction](Formal/Proof/DenseReduction.lean) |
| Theorem 1.2 | Rational rounding, expansion and padding, ground energy, output gaps, raw length and time bounds | [weighted_reduction_correct](Formal/Proof/WeightedTheorem.lean) · [expansion machine](Formal/Proof/ExpansionMachine.lean) |
| Theorem 1.3 | Occurrence lists to directed simple graphs, energy error at most αg/16, output gap 7αg/8, and total reduction | [occurrence_graph_many_one](Formal/Proof/OccurrenceManyOne.lean) · [raw_occurrence_reduction](Formal/Proof/RawOccurrenceGraph.lean) |
| Theorem 1.4 | Disjoint copies, exact scaling of energy and thresholds, fixed target polynomials and hidden promises | [graph_normalization_many_one](Formal/Proof/NormalizationMachine.lean) · [normalized reductions](Formal/Proof/NormalizedReduction.lean) · [instance-wise interpretation](Formal/Proof/UnionGap.lean) |
| Theorem 1.5 | StoqMA containment for an effectively approximable interaction, including graph-to-circuit and unary-length threshold algorithms | [effective_stoquastic_containment](Formal/Proof/MainContainment.lean) · [graph-to-circuit machine](Formal/Proof/GraphCodeWriter.lean) · [edge selector](Formal/Proof/SelectorIndex.lean) · [threshold machine](Formal/Proof/ThresholdMachine.lean) · [quantum measurement](Formal/Proof/QuantumMeasurement.lean) |
| Lemma 2.3 | Finite composition of affine spectral simulations, parameter lengths, fixed target gap and a total polynomial clock | [affine_chain_many_one](Formal/Proof/AffineChain.lean) · [composite_parameter_bits](Formal/Proof/AffineEncoding.lean) · [clocked reduction](Formal/Proof/PromiseKarp.lean) |
| Lemma 2.4 | Finite-family occurrence-list simulation, source-gap check, affine thresholds, padding and fallback | [family_occurrence_many_one](Formal/Proof/FamilyReduction.lean) · [source check](Formal/Proof/OccurrenceDecision.lean) |
| Lemma 2.6 | Rational matrix and unary precision to reversible gates, exact acceptance operator, clean ancillas, selected-pair and controlled variants | [local_matrix_gate_writer](Formal/Proof/LocalMatrixWriter.lean) · [reversible verifier](Formal/Proof/ReversibleVerifier.lean) · [acceptance operator](Formal/Proof/LocalAcceptance.lean) · [controlled circuits](Formal/Proof/PredicateCircuit.lean) |
| Lemma 3.3 | Mixed pinning graph, vertex and edge counts, and energy bounds for arbitrary finite external registers | [lemma_three_three](Formal/Proof/MixedTheorem.lean) |
| Lemma 3.4 | A common port graph and offset for every Hermitian environment, calibration, size and encoding bounds | [uniform energy and graph](Formal/Proof/PortTheorem.lean) · [energy and encoding](Formal/Proof/PortCertificate.lean) · [calibration](Formal/Proof/CalibrationMachine.lean) · [edge generation](Formal/Proof/PortRowMachine.lean) |
| Lemma 3.5 | Four fibres, effective energies and spectral gaps, uniqueness up to phase, overlap and leakage | [lemma_three_five](Formal/Proof/ChainTheorem.lean) |
| Lemma 3.6 | Overlapping work supports, assembled energy error, rational offset, graph size and pseudopolynomial construction | [lemma_three_six_energy](Formal/Proof/AssemblyTheorem.lean) · [size bounds](Formal/Proof/AssemblySize.lean) · [tile cache](Formal/Proof/TileCache.lean) · [tile schedule](Formal/Proof/TileSchedule.lean) |

The fixed unit-gap and fixed polynomial-target completeness statements, the hidden-qubit containment result, and the instance-wise union result have separate named declarations. [Unit-gap completeness and hidden-qubit containment](Formal/Proof/MainContainment.lean) · [Fixed-target completeness and union hardness](Formal/Proof/MainHardness.lean) · [Union counterexample](Formal/Proof/UnionGap.lean)
