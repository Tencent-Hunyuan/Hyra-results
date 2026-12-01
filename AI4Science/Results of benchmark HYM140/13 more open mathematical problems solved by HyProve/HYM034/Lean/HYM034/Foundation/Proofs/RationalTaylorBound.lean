module

public import HYM034.Foundation.Proofs.RationalTaylor

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- A uniform analytic quadratic error bound for the original map. All
four inverse factors are controlled at both curves, not only pointwise. -/
theorem rational_taylor_bound {s : ℝ} {a b c d : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hcr : RealFourierCoefficients c) (hdr : RealFourierCoefficients d)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hz : fourierNorm s (localWFourier c d) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier a b) ≤ 1 / 2)
    (hr : fourierNorm s (localQFourier c d) ≤ 1 / 2) :
    max (fourierNorm s (localTTaylorFourier a b c d))
        (fourierNorm s (localQTaylorFourier a b c d)) ≤
      500 * (max (fourierNorm s (fun k => c k - a k))
        (fourierNorm s (fun k => d k - b k))) ^ 2 := by
  let H := max (fourierNorm s (fun k => c k - a k))
    (fourierNorm s (fun k => d k - b k))
  have hH : 0 ≤ H := (fourierNorm_nonneg s _).trans (le_max_left _ _)
  obtain ⟨hdW, _, hdQ⟩ := rational_denominator_difference_bounds hs ha hb hc hd har hbr hcr hdr hw hz
  change fourierNorm s (fun k => localWFourier c d k - localWFourier a b k) ≤ 2 * H at hdW
  change fourierNorm s (fun k => localQFourier c d k - localQFourier a b k) ≤ 7 * H at hdQ
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have hZ : WeightedFourierSummable s (localWFourier c d) := weightedFourierSummable_sub hd hc
  obtain ⟨_, _, hQ, _, _, _⟩ := localQFourier_properties hs ha hb har hbr (by linarith)
  obtain ⟨_, _, hR, _, _, _⟩ := localQFourier_properties hs hc hd hcr hdr (by linarith)
  obtain ⟨hA, hAb⟩ := unitInverse_taylor_bound hs hW hZ hw hz
  change WeightedFourierSummable s (localInvWTaylorFourier a b c d) at hA
  change fourierNorm s (localInvWTaylorFourier a b c d) ≤ _ at hAb
  have hA32 : fourierNorm s (localInvWTaylorFourier a b c d) ≤ 32 * H ^ 2 := by
    calc
      _ ≤ 8 * (fourierNorm s (fun k => localWFourier c d k - localWFourier a b k)) ^ 2 := hAb
      _ ≤ 8 * (2 * H) ^ 2 := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by ring
  obtain ⟨hB, hBb⟩ := unitInverse_taylor_bound hs hQ hR hq hr
  change WeightedFourierSummable s (localInvQTaylorFourier a b c d) at hB
  change fourierNorm s (localInvQTaylorFourier a b c d) ≤ _ at hBb
  have hB392 : fourierNorm s (localInvQTaylorFourier a b c d) ≤ 392 * H ^ 2 := by
    calc
      _ ≤ 8 * (fourierNorm s (fun k => localQFourier c d k - localQFourier a b k)) ^ 2 := hBb
      _ ≤ 8 * (7 * H) ^ 2 := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have hHc : WeightedFourierSummable s (localQTaylorFourier a b c d) :=
    weightedFourierSummable_const_mul hA (1 / 2)
  have hH16 : fourierNorm s (localQTaylorFourier a b c d) ≤ 16 * H ^ 2 := by
    unfold localQTaylorFourier
    rw [fourierNorm_const_mul]
    norm_num
    linarith
  have hI : WeightedFourierSummable s (localInvQFourier a b) :=
    (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) hQ
      (by norm_num; linarith)).1
  have hI2 : fourierNorm s (localInvQFourier a b) ≤ 2 := unitInverse_norm_bound hs hQ hq
  have hII := weightedFourierSummable_convolution hs hI hI
  have hII4 : fourierNorm s (fourierConvolution (localInvQFourier a b) (localInvQFourier a b)) ≤ 4 := by
    calc
      _ ≤ fourierNorm s (localInvQFourier a b) * fourierNorm s (localInvQFourier a b) :=
        fourierNorm_convolution hs hI hI
      _ ≤ 2 * 2 := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by norm_num
  have hP := weightedFourierSummable_convolution hs hII hHc
  have hP64 : fourierNorm s (fourierConvolution
      (fourierConvolution (localInvQFourier a b) (localInvQFourier a b))
        (localQTaylorFourier a b c d)) ≤ 64 * H ^ 2 := by
    calc
      _ ≤ fourierNorm s (fourierConvolution (localInvQFourier a b) (localInvQFourier a b)) *
          fourierNorm s (localQTaylorFourier a b c d) := fourierNorm_convolution hs hII hHc
      _ ≤ 4 * (16 * H ^ 2) := by
        gcongr
        exact fourierNorm_nonneg _ _
      _ = _ := by ring
  have hsum := fourierNorm_add (weightedFourierSummable_const_mul hA (-1)) hB
  rw [fourierNorm_const_mul] at hsum
  simp only [norm_neg, norm_one, one_mul] at hsum
  have ht := fourierNorm_sub
    (weightedFourierSummable_add (weightedFourierSummable_const_mul hA (-1)) hB) hP
  change max (fourierNorm s (localTTaylorFourier a b c d))
    (fourierNorm s (localQTaylorFourier a b c d)) ≤ 500 * H ^ 2
  apply max_le
  · change fourierNorm s (fun k => -1 * localInvWTaylorFourier a b c d k +
      localInvQTaylorFourier a b c d k - fourierConvolution
        (fourierConvolution (localInvQFourier a b) (localInvQFourier a b))
          (localQTaylorFourier a b c d) k) ≤ _
    nlinarith [sq_nonneg H]
  · nlinarith [sq_nonneg H]

end HYM034.Foundation.Construction
