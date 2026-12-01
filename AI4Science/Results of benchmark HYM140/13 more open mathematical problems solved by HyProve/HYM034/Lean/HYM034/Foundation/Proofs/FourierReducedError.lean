module

public import HYM034.Foundation.Proofs.FourierCoordinates
public import HYM034.Foundation.Proofs.PlaneFourierDerivative
public import HYM034.Foundation.Proofs.CurveLinearization

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The first-column reducibility error is linear in the old invariance
defect, with precisely the derivative loss incurred by shrinking the strip. -/
theorem fourier_reduced_error_bound {F : Plane → Plane} {K V : ℝ → Plane}
    {L : ℝ → Plane →L[ℝ] Plane} {ξ s δ c : ℝ} {e₁ e₂ wa wb : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ) (hc : 0 < c)
    (he₁ : WeightedFourierSummable (s + δ) e₁) (he₂ : WeightedFourierSummable (s + δ) e₂)
    (he₁r : RealFourierCoefficients e₁) (he₂r : RealFourierCoefficients e₂)
    (hwa : WeightedFourierSummable s wa) (hwb : WeightedFourierSummable s wb)
    (hwar : RealFourierCoefficients wa) (hwbr : RealFourierCoefficients wb)
    (hden : fourierNorm s (tangentSquareRemainder c wa wb) < c)
    (hF : ∀ x, HasFDerivAt F (L x) (K x)) (hK : ∀ x, HasDerivAt K (V x) x)
    (hshift : ∀ x, V (x + ξ) = planeFourierSeries wa wb x)
    (hdefect : ∀ x, curveDefect F K ξ x = planeFourierSeries e₁ e₂ x) :
    ∃ a b : ℤ → ℂ, WeightedFourierSummable s a ∧ WeightedFourierSummable s b ∧
      RealFourierCoefficients a ∧ RealFourierCoefficients b ∧
      (∀ x, reducedError (L x) (V x) (V (x + ξ)) = planeFourierSeries a b x) ∧
      max (fourierNorm s a) (fourierNorm s b) ≤
        2 * analyticFrameBound s c wa wb * fourierDerivativeBound 1 δ *
          max (fourierNorm (s + δ) e₁) (fourierNorm (s + δ) e₂) := by
  have hda := weightedFourierSummable_derivative 1 hδ he₁
  have hdb := weightedFourierSummable_derivative 1 hδ he₂
  have hdar := realFourierCoefficients_derivative he₁r 1
  have hdbr := realFourierCoefficients_derivative he₂r 1
  obtain ⟨ha, hb, har, hbr, hev, hnorm⟩ :=
    coordinatesCoeff_properties hs.le hc hwa hwb hda hdb hwar hwbr hdar hdbr hden
  refine ⟨coordinatesFirstCoeff c wa wb (fourierDerivativeCoeff 1 e₁) (fourierDerivativeCoeff 1 e₂),
    coordinatesSecondCoeff wa wb (fourierDerivativeCoeff 1 e₁) (fourierDerivativeCoeff 1 e₂),
    ha, hb, har, hbr, ?_, ?_⟩
  · intro x
    rw [reducedError_eq_curveDefect_deriv (hF x) (hK x) (hK (x + ξ))]
    have hfun : curveDefect F K ξ = planeFourierSeries e₁ e₂ := funext hdefect
    rw [hfun, planeFourierSeries_deriv (add_pos hs hδ) he₁ he₂, hshift x]
    exact (hev x).symm
  · have hD := fourier_derivative_norm_max hδ he₁ he₂ 1
    have hG : 0 ≤ analyticFrameBound s c wa wb := by
      have hN : 0 ≤ max (fourierNorm s wa) (fourierNorm s wb) :=
        (fourierNorm_nonneg s wa).trans (le_max_left _ _)
      have hI : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c wa wb))⁻¹ :=
        inv_nonneg.mpr (sub_pos.mpr hden).le
      unfold analyticFrameBound
      positivity
    exact hnorm.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num) hG))

end HYM034.Foundation.Construction
