module

public import HYM034.Foundation.Proofs.RationalLinearBound
public import HYM034.Foundation.Proofs.UnitInverseStability

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Lipschitz control of the actual derivative on the common analytic
domain. Both base curves and the entire input vector field are controlled. -/
theorem rational_linear_difference_bound {s : ℝ} {a b c d h j : ℤ → ℂ}
    (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hcr : RealFourierCoefficients c) (hdr : RealFourierCoefficients d)
    (hhr : RealFourierCoefficients h) (hjr : RealFourierCoefficients j)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hz : fourierNorm s (localWFourier c d) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier a b) ≤ 1 / 2)
    (hr : fourierNorm s (localQFourier c d) ≤ 1 / 2) :
    max (fourierNorm s (fun k => localTLinearFourier c d h j k - localTLinearFourier a b h j k))
        (fourierNorm s (fun k => localQLinearFourier c d h j k - localQLinearFourier a b h j k)) ≤
      1000 * max (fourierNorm s (fun k => c k - a k)) (fourierNorm s (fun k => d k - b k)) *
        max (fourierNorm s h) (fourierNorm s j) := by
  let E := max (fourierNorm s (fun k => c k - a k)) (fourierNorm s (fun k => d k - b k))
  let H := max (fourierNorm s h) (fourierNorm s j)
  have hE : 0 ≤ E := (fourierNorm_nonneg s _).trans (le_max_left _ _)
  have hH : 0 ≤ H := (fourierNorm_nonneg s h).trans (le_max_left _ _)
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have hZ : WeightedFourierSummable s (localWFourier c d) := weightedFourierSummable_sub hd hc
  obtain ⟨hA, _, hQ, _, _, _⟩ := localQFourier_properties hs ha hb har hbr (by linarith)
  obtain ⟨hA', _, hQ', _, _, _⟩ := localQFourier_properties hs hc hd hcr hdr (by linarith)
  have hB : WeightedFourierSummable s (localInvQFourier a b) :=
    (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) hQ (by norm_num; linarith)).1
  have hB' : WeightedFourierSummable s (localInvQFourier c d) :=
    (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) hQ' (by norm_num; linarith)).1
  have hAA := weightedFourierSummable_convolution hs hA hA
  have hAA' := weightedFourierSummable_convolution hs hA' hA'
  have hBB := weightedFourierSummable_convolution hs hB hB
  have hBB' := weightedFourierSummable_convolution hs hB' hB'
  obtain ⟨hWe, _, hQe⟩ := rational_denominator_difference_bounds hs ha hb hc hd har hbr hcr hdr hw hz
  have hAAe : fourierNorm s (fun k =>
      fourierConvolution (localInvWFourier c d) (localInvWFourier c d) k -
      fourierConvolution (localInvWFourier a b) (localInvWFourier a b) k) ≤ 32 * E := by
    have hx := unitInverse_square_difference_bound hs hZ hW hz hw
    exact hx.trans (by change 16 * _ ≤ 32 * E; linarith)
  have hBBe : fourierNorm s (fun k =>
      fourierConvolution (localInvQFourier c d) (localInvQFourier c d) k -
      fourierConvolution (localInvQFourier a b) (localInvQFourier a b) k) ≤ 112 * E := by
    have hx := unitInverse_square_difference_bound hs hQ' hQ hr hq
    exact hx.trans (by change 16 * _ ≤ 112 * E; linarith)
  have hB2 : fourierNorm s (localInvQFourier a b) ≤ 2 := unitInverse_norm_bound hs hQ hq
  have hBB4 : fourierNorm s (fourierConvolution (localInvQFourier a b) (localInvQFourier a b)) ≤ 4 := by
    calc
      _ ≤ fourierNorm s (localInvQFourier a b) * fourierNorm s (localInvQFourier a b) :=
        fourierNorm_convolution hs hB hB
      _ ≤ 2 * 2 := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by norm_num
  have hdW : WeightedFourierSummable s (localWFourier h j) := weightedFourierSummable_sub hj hh
  have hdW2 : fourierNorm s (localWFourier h j) ≤ 2 * H := by
    have hhH : fourierNorm s h ≤ H := le_max_left _ _
    have hjH : fourierNorm s j ≤ H := le_max_right _ _
    exact (fourierNorm_sub hj hh).trans (by linarith)
  have hdA : WeightedFourierSummable s (localInvWLinearFourier a b h j) :=
    weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hAA hdW) (-1)
  have hdA' : WeightedFourierSummable s (localInvWLinearFourier c d h j) :=
    weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hAA' hdW) (-1)
  have hdAe : fourierNorm s (fun k => localInvWLinearFourier c d h j k -
      localInvWLinearFourier a b h j k) ≤ 64 * E * H := by
    unfold localInvWLinearFourier
    rw [fourierNorm_scaled_difference]
    simp only [norm_neg, norm_one, one_mul]
    have hp := fourierConvolution_difference_bound hs hAA' hdW hAA hdW
    have hzero : fourierNorm s (fun k => localWFourier h j k - localWFourier h j k) = 0 := by
      simp [fourierNorm, fourierWeight]
    rw [hzero, mul_zero, add_zero] at hp
    apply hp.trans
    calc
      fourierNorm s (fun k => fourierConvolution (localInvWFourier c d) (localInvWFourier c d) k -
          fourierConvolution (localInvWFourier a b) (localInvWFourier a b) k) *
          fourierNorm s (localWFourier h j) ≤ (32 * E) * (2 * H) := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by ring
  obtain ⟨_, hdQ, _, _, _⟩ := localTLinearFourier_properties hs ha hb hh hj har hbr hhr hjr
    (by linarith) (by linarith)
  obtain ⟨_, hdQ', _, _, _⟩ := localTLinearFourier_properties hs hc hd hh hj hcr hdr hhr hjr
    (by linarith) (by linarith)
  have hdQe : fourierNorm s (fun k => localQLinearFourier c d h j k -
      localQLinearFourier a b h j k) ≤ 32 * E * H := by
    have he : (fun k => localQLinearFourier c d h j k - localQLinearFourier a b h j k) =
        (fun k => (1 / 2 : ℂ) * (localInvWLinearFourier c d h j k - localInvWLinearFourier a b h j k)) := by
      funext k
      unfold localQLinearFourier
      ring
    rw [he, fourierNorm_const_mul]
    norm_num
    linarith
  have hdQ7 : fourierNorm s (localQLinearFourier c d h j) ≤ 7 * H :=
    (rational_linear_component_bounds hs hc hd hh hj hcr hdr hz hr).2.1
  have hdB : WeightedFourierSummable s (localInvQLinearFourier a b h j) :=
    weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hBB hdQ) (-1)
  have hdB' : WeightedFourierSummable s (localInvQLinearFourier c d h j) :=
    weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hBB' hdQ') (-1)
  have hdBe : fourierNorm s (fun k => localInvQLinearFourier c d h j k -
      localInvQLinearFourier a b h j k) ≤ 912 * E * H := by
    unfold localInvQLinearFourier
    rw [fourierNorm_scaled_difference]
    simp only [norm_neg, norm_one, one_mul]
    have hp := fourierConvolution_difference_bound hs hBB' hdQ' hBB hdQ
    apply hp.trans
    calc
      fourierNorm s (fun k => fourierConvolution (localInvQFourier c d) (localInvQFourier c d) k -
          fourierConvolution (localInvQFourier a b) (localInvQFourier a b) k) *
          fourierNorm s (localQLinearFourier c d h j) +
          fourierNorm s (fourierConvolution (localInvQFourier a b) (localInvQFourier a b)) *
          fourierNorm s (fun k => localQLinearFourier c d h j k - localQLinearFourier a b h j k) ≤
        (112 * E) * (7 * H) + 4 * (32 * E * H) := by
        gcongr <;> exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have hT : (fun k => localTLinearFourier c d h j k - localTLinearFourier a b h j k) =
      (fun k => (localInvQLinearFourier c d h j k - localInvQLinearFourier a b h j k) -
        (localInvWLinearFourier c d h j k - localInvWLinearFourier a b h j k)) := by
    funext k
    unfold localTLinearFourier
    ring
  apply max_le
  · rw [hT]
    have ht := fourierNorm_sub (weightedFourierSummable_sub hdB' hdB) (weightedFourierSummable_sub hdA' hdA)
    change _ ≤ 1000 * E * H
    nlinarith [mul_nonneg hE hH]
  · change _ ≤ 1000 * E * H
    nlinarith [mul_nonneg hE hH]

end HYM034.Foundation.Construction
