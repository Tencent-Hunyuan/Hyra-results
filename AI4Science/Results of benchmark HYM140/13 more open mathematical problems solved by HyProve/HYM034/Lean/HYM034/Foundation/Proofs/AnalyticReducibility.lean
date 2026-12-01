module

public import HYM034.Foundation.Proofs.FourierPerturbations
public import HYM034.Foundation.Proofs.ReducibilityBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def diagonalErrorCoeff (S a b : ℤ → ℂ) : ℤ → ℂ :=
  fourierConvolution (fun k => fourierConvolution S b k - a k)
    (fourierReciprocalNear 1 a)

/-- The small denominator in automatic reducibility is inverted on the
analytic strip, with a bound in the weighted coefficient norm. -/
theorem diagonalErrorCoeff_properties {s : ℝ} {S a b : ℤ → ℂ}
    (hs : 0 ≤ s) (hS : WeightedFourierSummable s S)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) (hsmall : fourierNorm s a ≤ 1 / 2) :
    WeightedFourierSummable s (diagonalErrorCoeff S a b) ∧
      RealFourierCoefficients (diagonalErrorCoeff S a b) ∧
      fourierNorm s (diagonalErrorCoeff S a b) ≤
        2 * (fourierNorm s S + 1) * max (fourierNorm s a) (fourierNorm s b) ∧
      (∀ x : ℝ, realFourierSeries (diagonalErrorCoeff S a b) x =
        (1 + realFourierSeries S x * realFourierSeries b x) /
          (1 + realFourierSeries a x) - 1) := by
  have hsmall' : fourierNorm s a < ‖(1 : ℂ)‖ := by norm_num; linarith
  obtain ⟨hi, hni, hei⟩ := fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0)
    ha hsmall'
  have hSb := weightedFourierSummable_convolution hs hS hb
  have hn := weightedFourierSummable_sub hSb ha
  have hinv : RealFourierCoefficients (fourierReciprocalNear 1 a) := by
    apply (realFourierCoefficients_iff hs hi).mpr
    intro x
    rw [← complexFourierSeries_real, hei x (by simpa using hs), complexFourierSeries_real_value har]
    simp
  have hnr : RealFourierCoefficients (fun k => fourierConvolution S b k - a k) := by
    intro k
    simp only [(realFourierCoefficients_convolution hs hS hb hSr hbr) k, har k, star_sub]
  have hinvBound : fourierNorm s (fourierReciprocalNear 1 a) ≤ 2 := by
    apply hni.trans
    norm_num only [norm_one]
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - fourierNorm s a)).mpr
    linarith
  have ha0 := fourierNorm_nonneg s a
  have hb0 := fourierNorm_nonneg s b
  have hS0 := fourierNorm_nonneg s S
  have hi0 := fourierNorm_nonneg s (fourierReciprocalNear 1 a)
  refine ⟨weightedFourierSummable_convolution hs hn hi,
    realFourierCoefficients_convolution hs hn hi hnr hinv, ?_, ?_⟩
  · calc
      _ ≤ fourierNorm s (fun k => fourierConvolution S b k - a k) *
          fourierNorm s (fourierReciprocalNear 1 a) := fourierNorm_convolution hs hn hi
      _ ≤ (fourierNorm s S * fourierNorm s b + fourierNorm s a) * 2 :=
        mul_le_mul ((fourierNorm_sub hSb ha).trans
          (add_le_add (fourierNorm_convolution hs hS hb) le_rfl)) hinvBound hi0 (by positivity)
      _ ≤ (fourierNorm s S * max (fourierNorm s a) (fourierNorm s b) +
          max (fourierNorm s a) (fourierNorm s b)) * 2 := by
            gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
      _ = _ := by ring
  · intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    have hne := constant_add_series_ne_zero ha hsmall' hx
    rw [complexFourierSeries_real_value har] at hne
    have he : complexFourierSeries (diagonalErrorCoeff S a b) x =
        (((1 + realFourierSeries S x * realFourierSeries b x) /
          (1 + realFourierSeries a x) - 1 : ℝ) : ℂ) := by
      unfold diagonalErrorCoeff
      rw [complexFourierSeries_convolution hn hi hx, complexFourierSeries_sub hSb ha hx,
        complexFourierSeries_convolution hS hb hx, hei x hx,
        complexFourierSeries_real_value hSr, complexFourierSeries_real_value hbr,
        complexFourierSeries_real_value har]
      push_cast
      field_simp
      ring
    simpa only [realFourierSeries, complexFourierSeries_real, Complex.ofReal_re] using congrArg Complex.re he

end HYM034.Foundation.Construction
