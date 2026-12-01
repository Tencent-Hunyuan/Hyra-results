module

public import HYM034.Foundation.Proofs.RationalLinearBound
public import HYM034.Foundation.Proofs.FourierCoordinates
public import HYM034.Foundation.Proofs.AutomaticReducibility

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def rationalShearCoeff (c : ℝ) (ka kb va vb wa wb : ℤ → ℂ) : ℤ → ℂ :=
  coordinatesFirstCoeff c wa wb
    (localTLinearFourier ka kb (normalFirstCoeff c va vb) (normalSecondCoeff c va vb))
    (localQLinearFourier ka kb (normalFirstCoeff c va vb) (normalSecondCoeff c va vb))

/-- The moving-frame shear is constructed from the rational map and the
two tangents. No separate existence of an analytic shear function is assumed. -/
theorem rationalShearCoeff_properties {s c : ℝ} {ka kb va vb wa wb : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (hka : WeightedFourierSummable s ka) (hkb : WeightedFourierSummable s kb)
    (hva : WeightedFourierSummable s va) (hvb : WeightedFourierSummable s vb)
    (hwa : WeightedFourierSummable s wa) (hwb : WeightedFourierSummable s wb)
    (hkar : RealFourierCoefficients ka) (hkbr : RealFourierCoefficients kb)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (hwar : RealFourierCoefficients wa) (hwbr : RealFourierCoefficients wb)
    (hw : fourierNorm s (localWFourier ka kb) ≤ 1 / 2)
    (hq : fourierNorm s (localQFourier ka kb) ≤ 1 / 2)
    (hdenV : fourierNorm s (tangentSquareRemainder c va vb) < c)
    (hdenW : fourierNorm s (tangentSquareRemainder c wa wb) < c) :
    WeightedFourierSummable s (rationalShearCoeff c ka kb va vb wa wb) ∧
      RealFourierCoefficients (rationalShearCoeff c ka kb va vb wa wb) ∧
      (∀ x, realFourierSeries (rationalShearCoeff c ka kb va vb wa wb) x =
        reducedShear (rationalTDerivative (planeFourierSeries ka kb x))
          (planeFourierSeries va vb x) (planeFourierSeries wa wb x)) ∧
      fourierNorm s (rationalShearCoeff c ka kb va vb wa wb) ≤
        80 * analyticFrameBound s c wa wb * max (fourierNorm s va) (fourierNorm s vb) *
          (c - fourierNorm s (tangentSquareRemainder c va vb))⁻¹ := by
  obtain ⟨hn₁, hn₂, hn₁r, hn₂r, hn₁b, hn₂b, hnval⟩ :=
    normalCoeff_properties hs hc hva hvb hvar hvbr hdenV
  obtain ⟨hd₁, hd₂, hd₁r, hd₂r, hdval⟩ := localTLinearFourier_properties hs hka hkb hn₁ hn₂
    hkar hkbr hn₁r hn₂r (by linarith) (by linarith)
  obtain ⟨hS, _, hSr, _, hSval, hSnorm⟩ :=
    coordinatesCoeff_properties hs hc hwa hwb hd₁ hd₂ hwar hwbr hd₁r hd₂r hdenW
  refine ⟨hS, hSr, ?_, ?_⟩
  · intro x
    have h := congrArg Prod.fst (hSval x)
    rw [hdval x, hnval x] at h
    change realFourierSeries (rationalShearCoeff c ka kb va vb wa wb) x = _ at h
    convert h using 1
    simp [reducedShear, reducedDerivative, tangentFrame, fstL, sndL]
  · have hInv : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c va vb))⁻¹ :=
      inv_nonneg.mpr (sub_pos.mpr hdenV).le
    have hN : max (fourierNorm s (normalFirstCoeff c va vb))
        (fourierNorm s (normalSecondCoeff c va vb)) ≤
          max (fourierNorm s va) (fourierNorm s vb) *
            (c - fourierNorm s (tangentSquareRemainder c va vb))⁻¹ := by
      apply max_le
      · exact hn₁b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hInv)
      · exact hn₂b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hInv)
    have hL := rational_linear_bound hs hka hkb hn₁ hn₂ hkar hkbr hw hq
    have hG : 0 ≤ analyticFrameBound s c wa wb := by
      have hN : 0 ≤ max (fourierNorm s wa) (fourierNorm s wb) :=
        (fourierNorm_nonneg s wa).trans (le_max_left _ _)
      have hI : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c wa wb))⁻¹ :=
        inv_nonneg.mpr (sub_pos.mpr hdenW).le
      unfold analyticFrameBound
      positivity
    apply (le_max_left _ _).trans (hSnorm.trans ?_)
    calc
      _ ≤ 2 * analyticFrameBound s c wa wb *
          (40 * (max (fourierNorm s va) (fourierNorm s vb) *
            (c - fourierNorm s (tangentSquareRemainder c va vb))⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hG)
        exact hL.trans (mul_le_mul_of_nonneg_left hN (by norm_num))
      _ = _ := by ring

end HYM034.Foundation.Construction
