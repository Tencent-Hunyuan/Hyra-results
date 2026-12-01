module

public import HYM034.Foundation.Proofs.UnitInverseEstimates
public import HYM034.Foundation.Proofs.RationalDifference

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem fourierNorm_scaled_difference (s : ℝ) (c : ℂ) (a b : ℤ → ℂ) :
    fourierNorm s (fun k => c * a k - c * b k) =
      ‖c‖ * fourierNorm s (fun k => a k - b k) := by
  simpa only [mul_sub] using fourierNorm_const_mul s (fun k => a k - b k) c

theorem unitInverse_square_difference_bound {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (haSmall : fourierNorm s a ≤ 1 / 2) (hbSmall : fourierNorm s b ≤ 1 / 2) :
    fourierNorm s (fun k =>
      fourierConvolution (fourierReciprocalNear 1 a) (fourierReciprocalNear 1 a) k -
      fourierConvolution (fourierReciprocalNear 1 b) (fourierReciprocalNear 1 b) k) ≤
        16 * fourierNorm s (fun k => a k - b k) := by
  have hi := (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) ha
    (by norm_num; linarith)).1
  have hj := (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) hb
    (by norm_num; linarith)).1
  have hi2 := unitInverse_norm_bound hs ha haSmall
  have hj2 := unitInverse_norm_bound hs hb hbSmall
  have hdiff := unitInverse_difference_bound hs ha hb haSmall hbSmall
  rw [fourierNorm_sub_comm s b a] at hdiff
  have hd0 := fourierNorm_nonneg s (fun k => a k - b k)
  have hi0 := fourierNorm_nonneg s (fourierReciprocalNear 1 a)
  have hij0 := fourierNorm_nonneg s (fun k => fourierReciprocalNear 1 a k - fourierReciprocalNear 1 b k)
  calc
    _ ≤ fourierNorm s (fun k => fourierReciprocalNear 1 a k - fourierReciprocalNear 1 b k) *
        fourierNorm s (fourierReciprocalNear 1 a) + fourierNorm s (fourierReciprocalNear 1 b) *
        fourierNorm s (fun k => fourierReciprocalNear 1 a k - fourierReciprocalNear 1 b k) :=
      fourierConvolution_difference_bound hs hi hi hj hj
    _ ≤ (4 * fourierNorm s (fun k => a k - b k)) * 2 +
        2 * (4 * fourierNorm s (fun k => a k - b k)) := by gcongr
    _ = _ := by ring

end HYM034.Foundation.Construction
