module

public import HYM034.Foundation.Proofs.RealFourierOperations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem realFourierSeries_real_mul (c : ℝ) (a : ℤ → ℂ) (x : ℝ) :
    realFourierSeries (fun k => (c : ℂ) * a k) x = c * realFourierSeries a x := by
  have h := congrArg Complex.re (complexFourierSeries_const_mul (c : ℂ) a (x : ℂ))
  simpa only [complexFourierSeries_real, realFourierSeries, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Real analytic reciprocal, including nonvanishing of the actual trace. -/
theorem realFourierInverse_properties {s c : ℝ} {r : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hr : WeightedFourierSummable s r)
    (hrr : RealFourierCoefficients r) (hsmall : fourierNorm s r < c) :
    WeightedFourierSummable s (fourierReciprocalNear c r) ∧
      RealFourierCoefficients (fourierReciprocalNear c r) ∧
      fourierNorm s (fourierReciprocalNear c r) ≤ (c - fourierNorm s r)⁻¹ ∧
      (∀ x, realFourierSeries (fourierReciprocalNear c r) x = (c + realFourierSeries r x)⁻¹) ∧
      (∀ x, c + realFourierSeries r x ≠ 0) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hn : fourierNorm s r < ‖(c : ℂ)‖ := by simpa [abs_of_pos hc] using hsmall
  obtain ⟨hi, hni, he⟩ := fourierReciprocalNear_properties hs hc' hr hn
  have hev : ∀ x : ℝ, complexFourierSeries (fourierReciprocalNear c r) x =
      (((c + realFourierSeries r x)⁻¹ : ℝ) : ℂ) := by
    intro x
    rw [he x (by simpa using hs), complexFourierSeries_real_value hrr]
    push_cast
    rfl
  refine ⟨hi, ?_, by simpa [abs_of_pos hc] using hni, ?_, ?_⟩
  · apply (realFourierCoefficients_iff hs hi).mpr
    intro x
    rw [← complexFourierSeries_real, hev]
    simp
  · intro x
    simpa only [complexFourierSeries_real, realFourierSeries, Complex.ofReal_re] using
      congrArg Complex.re (hev x)
  · intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    have hz := constant_add_series_ne_zero hr hn hx
    rw [complexFourierSeries_real_value hrr] at hz
    exact_mod_cast hz

end HYM034.Foundation.Construction
