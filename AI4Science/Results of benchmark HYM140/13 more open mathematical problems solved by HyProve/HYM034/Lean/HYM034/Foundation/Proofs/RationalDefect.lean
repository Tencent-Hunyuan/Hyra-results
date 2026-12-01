module

public import HYM034.Foundation.Proofs.RationalExactness
public import HYM034.Foundation.Proofs.FourierTranslationAlgebra
public import HYM034.Foundation.Proofs.RealFourierUniqueness
public import HYM034.Foundation.Proofs.PlaneFourierDerivative
public import HYM034.Foundation.Proofs.CurveLinearization

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem planeFourierSeries_norm_le {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) (x : ℝ) :
    ‖planeFourierSeries a b x‖ ≤ max (fourierNorm s a) (fourierNorm s b) := by
  have ha' := complexFourierSeries_norm_le ha (z := (x : ℂ)) (by simpa using hs)
  have hb' := complexFourierSeries_norm_le hb (z := (x : ℂ)) (by simpa using hs)
  change max ‖realFourierSeries a x‖ ‖realFourierSeries b x‖ ≤ _
  apply max_le_max
  · simpa only [realFourierSeries, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (fourierSeries a x)).trans (by simpa only [complexFourierSeries_real, fourierNorm] using! ha')
  · simpa only [realFourierSeries, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (fourierSeries b x)).trans (by simpa only [complexFourierSeries_real, fourierNorm] using! hb')

def rationalDefectFirstCoeff (ξ : ℝ) (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  localTFirstFourier a b k - translateFourierCoeff ξ a k

def rationalDefectSecondCoeff (ξ : ℝ) (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  localQFourier a b k - translateFourierCoeff ξ b k

theorem rationalDefectCoeff_properties {s ξ : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1) :
    WeightedFourierSummable s (rationalDefectFirstCoeff ξ a b) ∧
      WeightedFourierSummable s (rationalDefectSecondCoeff ξ a b) ∧
      RealFourierCoefficients (rationalDefectFirstCoeff ξ a b) ∧
      RealFourierCoefficients (rationalDefectSecondCoeff ξ a b) ∧
      (∀ x, planeFourierSeries (rationalDefectFirstCoeff ξ a b)
          (rationalDefectSecondCoeff ξ a b) x = curveDefect localT (planeFourierSeries a b) ξ x) := by
  obtain ⟨ht, hq', htr, hqr, hval⟩ := localTFourier_properties hs ha hb har hbr hw hq
  refine ⟨weightedFourierSummable_sub ht (weightedFourierSummable_translate ha ξ),
    weightedFourierSummable_sub hq' (weightedFourierSummable_translate hb ξ),
    realFourierCoefficients_sub htr (realFourierCoefficients_translate har ξ),
    realFourierCoefficients_sub hqr (realFourierCoefficients_translate hbr ξ), ?_⟩
  intro x
  change planeFourierSeries (fun k => localTFirstFourier a b k - translateFourierCoeff ξ a k)
    (fun k => localQFourier a b k - translateFourierCoeff ξ b k) x = _
  rw [planeFourierSeries_sub hs ht hq' (weightedFourierSummable_translate ha ξ)
    (weightedFourierSummable_translate hb ξ), hval x, planeFourierSeries_translate]
  rfl

end HYM034.Foundation.Construction
