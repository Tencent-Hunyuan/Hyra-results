module

public import HYM034.Foundation.Proofs.RationalMapFourier
public import HYM034.Foundation.Proofs.UnitInverseEstimates
public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem fourierNorm_sub_comm (s : ℝ) (a b : ℤ → ℂ) :
    fourierNorm s (fun k => a k - b k) = fourierNorm s (fun k => b k - a k) := by
  unfold fourierNorm
  apply tsum_congr
  intro k
  simp only [fourierWeight, norm_sub_rev]

/-- Lipschitz estimates for the two actual rational denominators. The
increment is measured in the same weighted Fourier algebra as the curves. -/
theorem rational_denominator_difference_bounds {s : ℝ} {a b c d : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hcr : RealFourierCoefficients c) (hdr : RealFourierCoefficients d)
    (hw : fourierNorm s (localWFourier a b) ≤ 1 / 2)
    (hz : fourierNorm s (localWFourier c d) ≤ 1 / 2) :
    let H := max (fourierNorm s (fun k => c k - a k))
      (fourierNorm s (fun k => d k - b k))
    fourierNorm s (fun k => localWFourier c d k - localWFourier a b k) ≤ 2 * H ∧
      fourierNorm s (fun k => localInvWFourier c d k - localInvWFourier a b k) ≤ 8 * H ∧
      fourierNorm s (fun k => localQFourier c d k - localQFourier a b k) ≤ 7 * H := by
  dsimp only
  let H := max (fourierNorm s (fun k => c k - a k))
    (fourierNorm s (fun k => d k - b k))
  have hH : 0 ≤ H := (fourierNorm_nonneg s _).trans (le_max_left _ _)
  have hh := weightedFourierSummable_sub hc ha
  have hj := weightedFourierSummable_sub hd hb
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have hZ : WeightedFourierSummable s (localWFourier c d) := weightedFourierSummable_sub hd hc
  have heW : (fun k => localWFourier c d k - localWFourier a b k) =
      (fun k => (d k - b k) - (c k - a k)) := by funext k; unfold localWFourier; ring
  have hhH : fourierNorm s (fun k => c k - a k) ≤ H := le_max_left _ _
  have hjH : fourierNorm s (fun k => d k - b k) ≤ H := le_max_right _ _
  have hdW : fourierNorm s (fun k => localWFourier c d k - localWFourier a b k) ≤ 2 * H := by
    rw [heW]
    exact (fourierNorm_sub hj hh).trans (by linarith)
  obtain ⟨hA, _, hQ, _, _, _⟩ := localQFourier_properties hs ha hb har hbr (by linarith)
  obtain ⟨hB, _, hR, _, _, _⟩ := localQFourier_properties hs hc hd hcr hdr (by linarith)
  have hi := unitInverse_difference_bound hs hW hZ hw hz
  change fourierNorm s (fun k => localInvWFourier a b k - localInvWFourier c d k) ≤ _ at hi
  rw [fourierNorm_sub_comm s (localInvWFourier a b) (localInvWFourier c d)] at hi
  have hdA : fourierNorm s (fun k => localInvWFourier c d k - localInvWFourier a b k) ≤ 8 * H := by
    linarith
  refine ⟨hdW, hdA, ?_⟩
  have heQ : (fun k => localQFourier c d k - localQFourier a b k) =
      (fun k => (localWFourier c d k - localWFourier a b k) - (1 / 2 : ℂ) *
        ((c k - a k) - (localInvWFourier c d k - localInvWFourier a b k))) := by
    funext k
    unfold localQFourier
    ring
  rw [heQ]
  have hsub := fourierNorm_sub hh (weightedFourierSummable_sub hB hA)
  have hn := fourierNorm_sub (weightedFourierSummable_sub hZ hW)
    (weightedFourierSummable_const_mul
      (weightedFourierSummable_sub hh (weightedFourierSummable_sub hB hA)) (1 / 2))
  rw [fourierNorm_const_mul] at hn
  norm_num at hn
  linarith

end HYM034.Foundation.Construction
