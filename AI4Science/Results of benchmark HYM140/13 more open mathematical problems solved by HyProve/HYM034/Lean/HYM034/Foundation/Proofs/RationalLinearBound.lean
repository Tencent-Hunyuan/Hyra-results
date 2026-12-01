module

public import HYM034.Foundation.Proofs.RationalLinearFourier
public import HYM034.Foundation.Proofs.UnitInverseEstimates
public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The true derivative of the rational map is bounded on the analytic
domain used in the iteration, including both inverse derivatives. -/
theorem rational_linear_component_bounds {s : ℝ} {a b h j : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier a b) ≤ 1 / 2) :
    fourierNorm s (localInvWLinearFourier a b h j) ≤ 8 * max (fourierNorm s h) (fourierNorm s j) ∧
      fourierNorm s (localQLinearFourier a b h j) ≤ 7 * max (fourierNorm s h) (fourierNorm s j) ∧
      fourierNorm s (localInvQLinearFourier a b h j) ≤ 28 * max (fourierNorm s h) (fourierNorm s j) ∧
      max (fourierNorm s (localTLinearFourier a b h j))
      (fourierNorm s (localQLinearFourier a b h j)) ≤
        40 * max (fourierNorm s h) (fourierNorm s j) := by
  let H := max (fourierNorm s h) (fourierNorm s j)
  have hH : 0 ≤ H := (fourierNorm_nonneg s h).trans (le_max_left _ _)
  have hhH : fourierNorm s h ≤ H := le_max_left _ _
  have hjH : fourierNorm s j ≤ H := le_max_right _ _
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  obtain ⟨hA, _, hQ, _, _, _⟩ := localQFourier_properties hs ha hb har hbr (by linarith)
  have hB : WeightedFourierSummable s (localInvQFourier a b) :=
    (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) hQ (by norm_num; linarith)).1
  have hA2 : fourierNorm s (localInvWFourier a b) ≤ 2 := unitInverse_norm_bound hs hW hw
  have hB2 : fourierNorm s (localInvQFourier a b) ≤ 2 := unitInverse_norm_bound hs hQ hq
  have hAA := weightedFourierSummable_convolution hs hA hA
  have hBB := weightedFourierSummable_convolution hs hB hB
  have hAA4 : fourierNorm s (fourierConvolution (localInvWFourier a b) (localInvWFourier a b)) ≤ 4 := by
    apply (fourierNorm_convolution hs hA hA).trans
    calc
      fourierNorm s (localInvWFourier a b) * fourierNorm s (localInvWFourier a b) ≤ 2 * 2 := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = (4 : ℝ) := by norm_num
  have hBB4 : fourierNorm s (fourierConvolution (localInvQFourier a b) (localInvQFourier a b)) ≤ 4 := by
    apply (fourierNorm_convolution hs hB hB).trans
    calc
      fourierNorm s (localInvQFourier a b) * fourierNorm s (localInvQFourier a b) ≤ 2 * 2 := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = (4 : ℝ) := by norm_num
  have hdW : WeightedFourierSummable s (localWFourier h j) := weightedFourierSummable_sub hj hh
  have hdW2 : fourierNorm s (localWFourier h j) ≤ 2 * H :=
    (fourierNorm_sub hj hh).trans (by linarith)
  have hdA : WeightedFourierSummable s (localInvWLinearFourier a b h j) :=
    weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hAA hdW) (-1)
  have hdA8 : fourierNorm s (localInvWLinearFourier a b h j) ≤ 8 * H := by
    unfold localInvWLinearFourier
    rw [fourierNorm_const_mul]
    simp only [norm_neg, norm_one, one_mul]
    apply (fourierNorm_convolution hs hAA hdW).trans
    calc
      _ ≤ 4 * (2 * H) := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have hdiff := weightedFourierSummable_sub hh hdA
  have hdQ : WeightedFourierSummable s (localQLinearFourier a b h j) :=
    weightedFourierSummable_sub hdW (weightedFourierSummable_const_mul hdiff (1 / 2))
  have hdQ7 : fourierNorm s (localQLinearFourier a b h j) ≤ 7 * H := by
    have h₁ := fourierNorm_sub hh hdA
    have h₂ := fourierNorm_sub hdW (weightedFourierSummable_const_mul hdiff (1 / 2))
    rw [fourierNorm_const_mul] at h₂
    norm_num at h₂
    change fourierNorm s (fun k => localWFourier h j k - (1 / 2 : ℂ) *
      (h k - localInvWLinearFourier a b h j k)) ≤ _
    linarith
  have hdB : WeightedFourierSummable s (localInvQLinearFourier a b h j) :=
    weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hBB hdQ) (-1)
  have hdB28 : fourierNorm s (localInvQLinearFourier a b h j) ≤ 28 * H := by
    unfold localInvQLinearFourier
    rw [fourierNorm_const_mul]
    simp only [norm_neg, norm_one, one_mul]
    apply (fourierNorm_convolution hs hBB hdQ).trans
    calc
      _ ≤ 4 * (7 * H) := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have hdT := fourierNorm_add hdiff hdB
  have hdiff9 := fourierNorm_sub hh hdA
  refine ⟨hdA8, hdQ7, hdB28, ?_⟩
  apply max_le
  · change fourierNorm s (fun k => h k - localInvWLinearFourier a b h j k +
      localInvQLinearFourier a b h j k) ≤ _
    linarith
  · linarith

theorem rational_linear_bound {s : ℝ} {a b h j : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier a b) ≤ 1 / 2) :
    max (fourierNorm s (localTLinearFourier a b h j))
      (fourierNorm s (localQLinearFourier a b h j)) ≤
        40 * max (fourierNorm s h) (fourierNorm s j) :=
  (rational_linear_component_bounds hs ha hb hh hj har hbr hw hq).2.2.2

end HYM034.Foundation.Construction
