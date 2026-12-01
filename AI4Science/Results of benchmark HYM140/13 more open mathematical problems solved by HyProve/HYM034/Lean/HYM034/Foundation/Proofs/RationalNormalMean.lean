module

public import HYM034.Foundation.Proofs.RationalDefect
public import HYM034.Foundation.Proofs.FourierNormalObstruction
public import HYM034.Foundation.Proofs.FourierCoordinates

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def normalDefectCoeff (ξ : ℝ) (va vb e₁ e₂ : ℤ → ℂ) : ℤ → ℂ :=
  coordinatesSecondCoeff (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) e₁ e₂

theorem normalDefectCoeff_properties {s ξ : ℝ} {va vb e₁ e₂ : ℤ → ℂ}
    (hs : 0 ≤ s)
    (hva : WeightedFourierSummable s va) (hvb : WeightedFourierSummable s vb)
    (he₁ : WeightedFourierSummable s e₁) (he₂ : WeightedFourierSummable s e₂)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (he₁r : RealFourierCoefficients e₁) (he₂r : RealFourierCoefficients e₂) :
    WeightedFourierSummable s (normalDefectCoeff ξ va vb e₁ e₂) ∧
      RealFourierCoefficients (normalDefectCoeff ξ va vb e₁ e₂) ∧
      (∀ x, realFourierSeries (normalDefectCoeff ξ va vb e₁ e₂) x =
        (frameCoordinates (planeFourierSeries va vb (x + ξ)) (planeFourierSeries e₁ e₂ x)).2) := by
  have hta := weightedFourierSummable_translate hva ξ
  have htb := weightedFourierSummable_translate hvb ξ
  have htar := realFourierCoefficients_translate hvar ξ
  have htbr := realFourierCoefficients_translate hvbr ξ
  have h₁ := weightedFourierSummable_convolution hs hta he₂
  have h₂ := weightedFourierSummable_convolution hs htb he₁
  refine ⟨weightedFourierSummable_sub h₁ h₂,
    realFourierCoefficients_sub (realFourierCoefficients_convolution hs hta he₂ htar he₂r)
      (realFourierCoefficients_convolution hs htb he₁ htbr he₁r), ?_⟩
  intro x
  unfold normalDefectCoeff coordinatesSecondCoeff
  rw [realFourierSeries_sub hs h₁ h₂,
    realFourierSeries_convolution hs hta he₂ htar he₂r,
    realFourierSeries_convolution hs htb he₁ htbr he₁r,
    realFourierSeries_translate, realFourierSeries_translate]
  simp [frameCoordinates, planeFourierSeries, fstL, sndL]
  ring

/-- The true normal obstruction for the rational map is quadratic in its
analytic invariance defect. Its exact primitive, derivative and Fourier mean
are all checked in the proof. -/
theorem rational_normal_mean_bound {s δ ξ ε : ℝ} {ka kb va vb e₁ e₂ : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hka : WeightedFourierSummable (s + δ) ka) (hkb : WeightedFourierSummable (s + δ) kb)
    (hva : WeightedFourierSummable (s + δ) va) (hvb : WeightedFourierSummable (s + δ) vb)
    (he₁ : WeightedFourierSummable (s + δ) e₁) (he₂ : WeightedFourierSummable (s + δ) e₂)
    (hkar : RealFourierCoefficients ka) (hkbr : RealFourierCoefficients kb)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (he₁r : RealFourierCoefficients e₁) (he₂r : RealFourierCoefficients e₂)
    (hkW : fourierNorm (s + δ) (localWFourier ka kb) < 1)
    (hkQ : fourierNorm (s + δ) (localQFourier ka kb) < 1)
    (hderiv : ∀ x, HasDerivAt (planeFourierSeries ka kb) (planeFourierSeries va vb x) x)
    (herr : ∀ x, curveDefect localT (planeFourierSeries ka kb) ξ x = planeFourierSeries e₁ e₂ x)
    (hbound : max (fourierNorm (s + δ) e₁) (fourierNorm (s + δ) e₂) ≤ ε) :
    |(normalDefectCoeff ξ va vb e₁ e₂ 0).re| ≤ fourierDerivativeBound 1 δ * ε ^ 2 := by
  have hsd : 0 < s + δ := add_pos hs hδ
  have hF := rational_derivative_on_curve hsd.le hka hkb hkar hkbr hkW hkQ
  have hP := rational_exactness_on_curve hsd.le hka hkb hkar hkbr hkW hkQ
  have hV : Continuous (planeFourierSeries va vb) := (planeFourierSeries_contDiff hsd hva hvb).continuous
  have hda := weightedFourierSummable_derivative 1 hδ he₁
  have hdb := weightedFourierSummable_derivative 1 hδ he₂
  have hdf : ∀ x, rationalTDerivative (planeFourierSeries ka kb x) (planeFourierSeries va vb x) -
      planeFourierSeries va vb (x + ξ) =
        planeFourierSeries (fourierDerivativeCoeff 1 e₁) (fourierDerivativeCoeff 1 e₂) x := by
    intro x
    have h := (hasDerivAt_curveDefect (hF x) (hderiv x) (hderiv (x + ξ))).deriv
    rw [show curveDefect localT (planeFourierSeries ka kb) ξ = planeFourierSeries e₁ e₂ from funext herr,
      planeFourierSeries_deriv hsd he₁ he₂] at h
    exact h.symm
  have hLV : Continuous (fun x => rationalTDerivative (planeFourierSeries ka kb x)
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
      ‖curveDefect localT (planeFourierSeries ka kb) ξ x‖ ≤ ε := by
    intro x _
    rw [herr x]
    exact (planeFourierSeries_norm_le hsd.le he₁ he₂ x).trans hbound
  have hDE : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖rationalTDerivative (planeFourierSeries ka kb x) (planeFourierSeries va vb x) -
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

end HYM034.Foundation.Construction
