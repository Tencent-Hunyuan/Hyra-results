module

public import HYM034.Foundation.Proofs.FrameChangeShear
public import HYM034.Foundation.Proofs.FourierRealMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

/-- The coordinate-change term has zero mean. The remaining error is
retained explicitly, rather than declaring the mean twist invariant for
an only approximately invariant curve. -/
theorem shear_mean_transfer {S β e : ℝ → ℝ} {s ξ : ℝ}
    (hβ : Continuous β) (hp : Function.Periodic β 1) (he : Continuous e)
    (hS : ∀ x, S x = s + β (x+ξ) - β x + e x) :
    (∫ x in (0 : ℝ)..1, S x) = s + ∫ x in (0 : ℝ)..1, e x := by
  have hiβ : IntervalIntegrable β MeasureTheory.volume 0 1 := hβ.intervalIntegrable 0 1
  have hiβs : IntervalIntegrable (fun x => β (x+ξ)) MeasureTheory.volume 0 1 :=
    (hβ.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hie : IntervalIntegrable e MeasureTheory.volume 0 1 := he.intervalIntegrable 0 1
  have his : IntervalIntegrable (fun _ : ℝ => s) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hshift : (∫ x in (0 : ℝ)..1, β (x+ξ)) = ∫ x in (0 : ℝ)..1, β x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm ξ 1] using hp.intervalIntegral_add_eq ξ 0
  simp_rw [hS]
  rw [intervalIntegral.integral_add ((his.add hiβs).sub hiβ) hie,
    intervalIntegral.integral_sub (his.add hiβs) hiβ,
    intervalIntegral.integral_add his hiβs, hshift]
  simp

theorem shear_mean_error_bound {S β e : ℝ → ℝ} {s ξ η : ℝ}
    (hβ : Continuous β) (hp : Function.Periodic β 1) (he : Continuous e)
    (hS : ∀ x, S x = s + β (x+ξ) - β x + e x)
    (herr : ∀ x, |e x| ≤ η) :
    |s| - η ≤ |∫ x in (0 : ℝ)..1, S x| := by
  have hb : |∫ x in (0 : ℝ)..1, e x| ≤ η := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := e) (C := η) (a := (0 : ℝ)) (b := 1) (fun x _ => herr x)
  rw [shear_mean_transfer hβ hp he hS]
  have htri := abs_sub (s + ∫ x in (0 : ℝ)..1, e x) (∫ x in (0 : ℝ)..1, e x)
  simp only [add_sub_cancel_right] at htri
  linarith

theorem shear_fourier_mean_lower_bound {a : ℤ → ℂ} {σ s ξ η : ℝ} {β e : ℝ → ℝ}
    (hσ : 0 < σ) (ha : WeightedFourierSummable σ a)
    (hβ : Continuous β) (hp : Function.Periodic β 1) (he : Continuous e)
    (hS : ∀ x, realFourierSeries a x = s + β (x+ξ) - β x + e x)
    (herr : ∀ x, |e x| ≤ η) :
    |s| - η ≤ ‖a 0‖ := by
  have h := shear_mean_error_bound hβ hp he hS herr
  rw [integral_realFourierSeries hσ ha] at h
  exact h.trans (Complex.abs_re_le_norm _)

end HYM034.Foundation.Construction
