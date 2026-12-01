module

public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem fourierNorm_sub_triangle {s : ℝ} {a b c : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) :
    fourierNorm s (fun k => a k - c k) ≤
      fourierNorm s (fun k => a k - b k) + fourierNorm s (fun k => b k - c k) := by
  have h := fourierNorm_add (weightedFourierSummable_sub ha hb) (weightedFourierSummable_sub hb hc)
  simpa only [sub_add_sub_cancel] using h

theorem fourier_maxNorm_sub_triangle {s : ℝ} {a b c d u v : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v) :
    max (fourierNorm s (fun k => a k - u k)) (fourierNorm s (fun k => b k - v k)) ≤
      max (fourierNorm s (fun k => a k - c k)) (fourierNorm s (fun k => b k - d k)) +
      max (fourierNorm s (fun k => c k - u k)) (fourierNorm s (fun k => d k - v k)) := by
  apply max_le
  · exact (fourierNorm_sub_triangle ha hc hu).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (fourierNorm_sub_triangle hb hd hv).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

end HYM034.Foundation.Construction
