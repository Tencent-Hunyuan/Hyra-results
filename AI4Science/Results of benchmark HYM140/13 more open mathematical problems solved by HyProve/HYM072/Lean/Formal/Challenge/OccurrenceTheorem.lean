import Formal.OccurrenceTheorem

namespace HYM072
variable {n m M : ℕ}

theorem occurrence_target_monotone (R : ℕ → ℚ) (mono : Monotone R) (hp : ∀ x, 0≤R x) :
    Monotone (occurrenceTarget R) := by
  sorry


theorem occurrence_to_graph (N : ℕ) (a b : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n)
    (R : ℕ → ℚ) (mono : Monotone R) (rpos : ∀ i, 1≤R i) (hN : 1≤N) (hm : m≤N) (hM : M≤N)
    (gap : 1/R N≤b-a) :
    let g := b-a
    let K := chainCount reductionScaleConstant N g
    let L := chainScale K
    let α := chainAlpha L
    let β := assemblyOffset K (portTolerance m M L g) w u v
    let η := α*g/16
    let z := occurrenceOutput N a b w u v
    let source := matrixGround (workTerms w+pairTerms u v)
    let output := wireGraphEnergy fixedInteraction z
    legalGraph z ∧ N≤z.1 ∧ 1/scaleDominator reductionScaleConstant N (R N)≤α ∧
      |output-((β:ℝ)+(α:ℝ)*source)|≤η ∧ z.2.2.1.value=β+α*a+η ∧ z.2.2.2.value=β+α*b-η ∧
      z.2.2.2.value-z.2.2.1.value=7*α*g/8 ∧ 1/occurrenceTarget R z.1≤z.2.2.2.value-z.2.2.1.value ∧
      (source≤a → output≤z.2.2.1.value) ∧ (b≤source → (z.2.2.2.value:ℝ)≤output) := by
  sorry

end HYM072
