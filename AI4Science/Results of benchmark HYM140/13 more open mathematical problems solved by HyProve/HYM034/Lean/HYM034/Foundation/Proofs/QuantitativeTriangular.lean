module

public import HYM034.Foundation.Proofs.TriangularCohomology
public import HYM034.Foundation.Proofs.TriangularBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The explicit coupled solution satisfies both the equations and quantitative
strip bounds. The same Fourier coefficients occur in all conclusions. -/
theorem quantitative_triangular_cohomology {ξ C s δ : ℝ} {K : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hS0 : S 0 ≠ 0) (hb0 : b 0 = 0) :
    let M := cohomologyBound C δ K
    let SN := fourierNorm (s + 2 * δ) S
    let A := fourierNorm (s + 2 * δ) a + SN * (M * fourierNorm (s + 2 * δ) b)
    ∃ u v : ℂ → ℂ,
      DifferentiableOn ℂ u (fourierStrip s) ∧ DifferentiableOn ℂ v (fourierStrip s) ∧
      (∀ z, u (z + 1) = u z) ∧ (∀ z, v (z + 1) = v z) ∧
      (∀ z ∈ fourierStrip s,
        u (z + ξ) - u z - complexFourierSeries S z * v z = complexFourierSeries a z ∧
        v (z + ξ) - v z = complexFourierSeries b z) ∧
      (∀ z ∈ fourierStrip s, ‖u z‖ ≤ M * (A + (A / ‖S 0‖) * SN)) ∧
      (∀ z ∈ fourierStrip s,
        ‖v z‖ ≤ M * fourierNorm (s + 2 * δ) b + A / ‖S 0‖) := by
  obtain ⟨hu, hv, _, hbu, hbv⟩ := triangular_coefficient_bounds hC hB hK hs hδ hS ha hb
  obtain ⟨hdu, hdv, hpu, hpv, he⟩ :=
    triangular_cohomology_explicit hC hB hK hs hδ hS ha hb hS0 hb0
  refine ⟨complexFourierSeries (triangularU ξ S a b),
    complexFourierSeries (triangularV ξ S a b), hdu, hdv, hpu, hpv, he, ?_, ?_⟩
  · intro z hz
    exact (complexFourierSeries_norm_le hu hz.le).trans hbu
  · intro z hz
    exact (complexFourierSeries_norm_le hv (hz.le.trans (by linarith))).trans hbv

end HYM034.Foundation.Construction
