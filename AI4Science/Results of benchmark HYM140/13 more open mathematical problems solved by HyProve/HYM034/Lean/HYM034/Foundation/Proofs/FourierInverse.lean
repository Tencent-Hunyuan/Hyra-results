module

public import HYM034.Foundation.Proofs.FourierGeometric
public import HYM034.Foundation.Proofs.FourierReality

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem weightedFourierSummable_sub {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    WeightedFourierSummable s (fun k => a k - b k) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    weightedFourierSummable_add ha (weightedFourierSummable_const_mul hb (-1))

theorem complexFourierSeries_sub {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    complexFourierSeries (fun k => a k - b k) z =
      complexFourierSeries a z - complexFourierSeries b z := by
  have he := complexFourierSeries_add ha (weightedFourierSummable_const_mul hb (-1)) hz
  rw [complexFourierSeries_const_mul] at he
  simpa only [neg_one_mul, sub_eq_add_neg] using he

theorem constant_add_series_ne_zero {s : ℝ} {c : ℂ} {r : ℤ → ℂ}
    (hr : WeightedFourierSummable s r) (hsmall : fourierNorm s r < ‖c‖)
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) : c + complexFourierSeries r z ≠ 0 := by
  intro h
  have hle := complexFourierSeries_norm_le hr hz
  have heq : complexFourierSeries r z = -c := by linear_combination h
  rw [heq, norm_neg] at hle
  exact (not_le_of_gt hsmall) hle

/-- The constructed analytic reciprocal is an inverse of coefficients as
well as of pointwise functions. -/
theorem fourierReciprocalNear_inverse {s : ℝ} {c : ℂ} {r : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : c ≠ 0) (hr : WeightedFourierSummable s r)
    (hsmall : fourierNorm s r < ‖c‖) :
    fourierConvolution (fun k => constantFourierCoeff c k + r k)
      (fourierReciprocalNear c r) = constantFourierCoeff 1 := by
  have hden := weightedFourierSummable_add (weightedFourierSummable_constant s c) hr
  obtain ⟨hinv, _, heinv⟩ := fourierReciprocalNear_properties hs hc hr hsmall
  apply complexFourierSeries_injective hs (weightedFourierSummable_convolution hs hden hinv)
    (weightedFourierSummable_constant s 1)
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  rw [complexFourierSeries_convolution hden hinv hx,
    complexFourierSeries_add (weightedFourierSummable_constant s c) hr hx,
    complexFourierSeries_constant, complexFourierSeries_constant, heinv x hx]
  exact mul_inv_cancel₀ (constant_add_series_ne_zero hr hsmall hx)

theorem fourierReciprocalNear_difference {s : ℝ} {c : ℂ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : c ≠ 0) (hr : WeightedFourierSummable s r)
    (hq : WeightedFourierSummable s q)
    (hsmallr : fourierNorm s r < ‖c‖) (hsmallq : fourierNorm s q < ‖c‖) :
    (fun k => fourierReciprocalNear c r k - fourierReciprocalNear c q k) =
      fourierConvolution (fourierConvolution (fourierReciprocalNear c r)
        (fun k => q k - r k)) (fourierReciprocalNear c q) := by
  obtain ⟨hir, _, her⟩ := fourierReciprocalNear_properties hs hc hr hsmallr
  obtain ⟨hiq, _, heq⟩ := fourierReciprocalNear_properties hs hc hq hsmallq
  have hd := weightedFourierSummable_sub hq hr
  have hprod := weightedFourierSummable_convolution hs hir hd
  apply complexFourierSeries_injective hs (weightedFourierSummable_sub hir hiq)
    (weightedFourierSummable_convolution hs hprod hiq)
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  rw [complexFourierSeries_sub hir hiq hx,
    complexFourierSeries_convolution hprod hiq hx,
    complexFourierSeries_convolution hir hd hx, complexFourierSeries_sub hq hr hx,
    her x hx, heq x hx]
  have hnr := constant_add_series_ne_zero hr hsmallr hx
  have hnq := constant_add_series_ne_zero hq hsmallq hx
  field_simp
  ring

theorem fourierReciprocalNear_difference_bound {s : ℝ} {c : ℂ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : c ≠ 0) (hr : WeightedFourierSummable s r)
    (hq : WeightedFourierSummable s q)
    (hsmallr : fourierNorm s r < ‖c‖) (hsmallq : fourierNorm s q < ‖c‖) :
    fourierNorm s (fun k => fourierReciprocalNear c r k - fourierReciprocalNear c q k) ≤
      (‖c‖ - fourierNorm s r)⁻¹ * fourierNorm s (fun k => q k - r k) *
        (‖c‖ - fourierNorm s q)⁻¹ := by
  obtain ⟨hir, hnr, _⟩ := fourierReciprocalNear_properties hs hc hr hsmallr
  obtain ⟨hiq, hnq, _⟩ := fourierReciprocalNear_properties hs hc hq hsmallq
  have hd := weightedFourierSummable_sub hq hr
  rw [fourierReciprocalNear_difference hs hc hr hq hsmallr hsmallq]
  calc
    _ ≤ fourierNorm s (fourierConvolution (fourierReciprocalNear c r) (fun k => q k - r k)) *
        fourierNorm s (fourierReciprocalNear c q) :=
      fourierNorm_convolution hs (weightedFourierSummable_convolution hs hir hd) hiq
    _ ≤ (fourierNorm s (fourierReciprocalNear c r) * fourierNorm s (fun k => q k - r k)) *
        fourierNorm s (fourierReciprocalNear c q) :=
      mul_le_mul_of_nonneg_right (fourierNorm_convolution hs hir hd) (fourierNorm_nonneg _ _)
    _ ≤ _ := by
      have hpos : 0 ≤ (‖c‖ - fourierNorm s r)⁻¹ := inv_nonneg.mpr (le_of_lt (sub_pos.mpr hsmallr))
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hnr (fourierNorm_nonneg _ _)) hnq
        (fourierNorm_nonneg _ _) (mul_nonneg hpos (fourierNorm_nonneg _ _))

end HYM034.Foundation.Construction
