module

public import HYM034.Foundation.Proofs.ComplexFourier

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem complexRotationCohomology_term {ξ C : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (ha0 : a 0 = 0)
    (k : ℤ) (z : ℂ) :
    rotationCohomologyCoeff ξ a k * fourierCharacter k (z + ξ) -
      rotationCohomologyCoeff ξ a k * fourierCharacter k z =
        a k * fourierCharacter k z := by
  by_cases hk : k = 0
  · simp [hk, ha0, rotationCohomologyCoeff]
  · have hd := discrete_small_divisor_int_ne_zero hC hB k hk
    rw [rotationCohomologyCoeff, ite_eq_right hk, fourierCharacter_add,
      fourierCharacter_real]
    field_simp

theorem complexRotationCohomology_equation {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) (ha0 : a 0 = 0)
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    complexFourierSeries (rotationCohomologyCoeff ξ a) (z + ξ) -
      complexFourierSeries (rotationCohomologyCoeff ξ a) z =
        complexFourierSeries a z := by
  have hb := weightedFourierSummable_cohomology hC hB hK hδ ha
  have hz' : |2 * Real.pi * (z + (ξ : ℂ)).im| ≤ s := by simpa using hz
  unfold complexFourierSeries
  rw [← Summable.tsum_sub (weightedFourierSummable_complex_summable hb hz')
    (weightedFourierSummable_complex_summable hb hz)]
  exact tsum_congr fun k => complexRotationCohomology_term hC hB ha0 k z

/-- The linear discrete equation has a periodic holomorphic solution on every
strictly smaller strip, with an explicit analytic-loss bound. The Diophantine
bound is an explicit hypothesis here, not an assumption about the final map. -/
theorem analytic_rotation_cohomology {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) (ha0 : a 0 = 0) :
    ∃ u : ℂ → ℂ,
      DifferentiableOn ℂ u (fourierStrip s) ∧
      (∀ z, u (z + 1) = u z) ∧
      (∀ z ∈ fourierStrip s, u (z + ξ) - u z = complexFourierSeries a z) ∧
      ∀ z ∈ fourierStrip s,
        ‖u z‖ ≤ cohomologyBound C δ K * ∑' k, fourierWeight (s + δ) a k := by
  have hb := weightedFourierSummable_cohomology hC hB hK hδ ha
  refine ⟨complexFourierSeries (rotationCohomologyCoeff ξ a),
    differentiableOn_complexFourierSeries hb,
    complexFourierSeries_periodic _, ?_, ?_⟩
  · intro z hz
    exact complexRotationCohomology_equation hC hB hK hδ ha ha0 hz.le
  · intro z hz
    exact (complexFourierSeries_norm_le hb hz.le).trans
      (weightedFourierSum_cohomology_bound hC hB hK hδ ha)

end HYM034.Foundation.Construction
