module

public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

/-- A difference estimate for the two products in an inverse-frame coordinate.
The estimate is in the analytic Fourier norm, rather than only on the real axis. -/
theorem fourier_cross_difference_bound {s E H M N : ℝ}
    {a b c d u v w z : ℤ → ℂ}
    (hs : 0 ≤ s) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (hw : WeightedFourierSummable s w) (hz : WeightedFourierSummable s z)
    (huM : fourierNorm s u ≤ M) (hvM : fourierNorm s v ≤ M)
    (hcN : fourierNorm s c ≤ N) (hdN : fourierNorm s d ≤ N)
    (hau : fourierNorm s (fun k => a k - u k) ≤ E)
    (hbv : fourierNorm s (fun k => b k - v k) ≤ E)
    (hcw : fourierNorm s (fun k => c k - w k) ≤ H)
    (hdz : fourierNorm s (fun k => d k - z k) ≤ H) :
    fourierNorm s (fun k => (fourierConvolution a d k - fourierConvolution b c k) -
      (fourierConvolution u z k - fourierConvolution v w k)) ≤ 2 * (E * N + M * H) := by
  have he : (fun k => (fourierConvolution a d k - fourierConvolution b c k) -
      (fourierConvolution u z k - fourierConvolution v w k)) =
      (fun k => (fourierConvolution a d k - fourierConvolution u z k) -
        (fourierConvolution b c k - fourierConvolution v w k)) := by
    funext k
    ring
  rw [he]
  have h₁ := fourierConvolution_difference_bound hs ha hd hu hz
  have h₂ := fourierConvolution_difference_bound hs hb hc hv hw
  have h₃ := fourierNorm_sub
    (weightedFourierSummable_sub (weightedFourierSummable_convolution hs ha hd)
      (weightedFourierSummable_convolution hs hu hz))
    (weightedFourierSummable_sub (weightedFourierSummable_convolution hs hb hc)
      (weightedFourierSummable_convolution hs hv hw))
  apply h₃.trans
  calc
    _ ≤ (fourierNorm s (fun k => a k - u k) * fourierNorm s d +
        fourierNorm s u * fourierNorm s (fun k => d k - z k)) +
      (fourierNorm s (fun k => b k - v k) * fourierNorm s c +
        fourierNorm s v * fourierNorm s (fun k => c k - w k)) := add_le_add h₁ h₂
    _ ≤ (E * N + M * H) + (E * N + M * H) := by
      gcongr <;> exact fourierNorm_nonneg _ _
    _ = _ := by ring

end HYM034.Foundation.Construction
