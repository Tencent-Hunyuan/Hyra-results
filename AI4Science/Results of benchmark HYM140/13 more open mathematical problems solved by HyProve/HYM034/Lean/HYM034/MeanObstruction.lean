module

public import HYM034.CurveData

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory HYM034.Foundation HYM034.Foundation.Construction
namespace HYM034.KAM

/-- Exactness makes the average normal error quadratic in the curve defect. -/
theorem normal_mean_bound {F : Plane → Plane} {P : Plane → ℝ} {s δ ξ ε : ℝ} {ka kb va vb e₁ e₂ : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hva : WeightedFourierSummable (s + δ) va) (hvb : WeightedFourierSummable (s + δ) vb)
    (he₁ : WeightedFourierSummable (s + δ) e₁) (he₂ : WeightedFourierSummable (s + δ) e₂)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (he₁r : RealFourierCoefficients e₁) (he₂r : RealFourierCoefficients e₂)
    (hF : ∀ x : ℝ, HasFDerivAt F (fderiv ℝ F (planeFourierSeries ka kb x)) (planeFourierSeries ka kb x))
    (hP : ∀ x : ℝ, HasLiouvillePrimitiveAt F (fderiv ℝ F (planeFourierSeries ka kb x)) P (planeFourierSeries ka kb x))
    (hderiv : ∀ x, HasDerivAt (planeFourierSeries ka kb) (planeFourierSeries va vb x) x)
    (herr : ∀ x, curveDefect F (planeFourierSeries ka kb) ξ x = planeFourierSeries e₁ e₂ x)
    (hbound : max (fourierNorm (s + δ) e₁) (fourierNorm (s + δ) e₂) ≤ ε) :
    |(normalDefectCoeff ξ va vb e₁ e₂ 0).re| ≤ fourierDerivativeBound 1 δ * ε ^ 2 := by
  have hsd : 0 < s + δ := add_pos hs hδ
  have hV : Continuous (planeFourierSeries va vb) := (planeFourierSeries_contDiff hsd hva hvb).continuous
  have hda := weightedFourierSummable_derivative 1 hδ he₁
  have hdb := weightedFourierSummable_derivative 1 hδ he₂
  have hdf : ∀ x, fderiv ℝ F (planeFourierSeries ka kb x) (planeFourierSeries va vb x) -
      planeFourierSeries va vb (x + ξ) =
        planeFourierSeries (fourierDerivativeCoeff 1 e₁) (fourierDerivativeCoeff 1 e₂) x := by
    intro x
    have h := (hasDerivAt_curveDefect (hF x) (hderiv x) (hderiv (x + ξ))).deriv
    rw [show curveDefect F (planeFourierSeries ka kb) ξ = planeFourierSeries e₁ e₂ from funext herr,
      planeFourierSeries_deriv hsd he₁ he₂] at h
    exact h.symm
  have hLV : Continuous (fun x => fderiv ℝ F (planeFourierSeries ka kb x)
      (planeFourierSeries va vb x)) := by
    have hc : Continuous (fun x : ℝ =>
        planeFourierSeries (fourierDerivativeCoeff 1 e₁) (fourierDerivativeCoeff 1 e₂) x +
        planeFourierSeries va vb (x + ξ)) :=
      (planeFourierSeries_contDiff hs hda hdb).continuous.add
        (hV.comp (continuous_id.add continuous_const))
    apply hc.congr
    intro x
    exact (sub_eq_iff_eq_add.mp (hdf x)).symm
  have hDb : 0 ≤ fourierDerivativeBound 1 δ := by unfold fourierDerivativeBound; positivity
  have hE : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖curveDefect F (planeFourierSeries ka kb) ξ x‖ ≤ ε := by
    intro x _
    rw [herr x]
    exact (planeFourierSeries_norm_le hsd.le he₁ he₂ x).trans hbound
  have hDE : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖fderiv ℝ F (planeFourierSeries ka kb x) (planeFourierSeries va vb x) -
        planeFourierSeries va vb (x + ξ)‖ ≤ fourierDerivativeBound 1 δ * ε := by
    intro x _
    rw [hdf x]
    exact (planeFourierSeries_norm_le hs.le hda hdb x).trans
      ((fourier_derivative_norm_max hδ he₁ he₂ 1).trans
        (mul_le_mul_of_nonneg_left hbound hDb))
  obtain ⟨hb, _, hval⟩ := normalDefectCoeff_properties hsd.le hva hvb he₁ he₂ hvar hvbr he₁r he₂r
  have hm := normal_fourier_mean_bound hsd hb (planeFourierSeries_periodic ka kb)
    hderiv hV hLV hF hP (fun x => by rw [herr x]; exact hval x) hE hDE
  calc
    _ ≤ ε * (fourierDerivativeBound 1 δ * ε) := hm
    _ = _ := by ring


end HYM034.KAM
