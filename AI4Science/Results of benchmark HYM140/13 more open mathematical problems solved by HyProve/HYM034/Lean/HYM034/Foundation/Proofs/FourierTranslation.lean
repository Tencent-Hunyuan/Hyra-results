module

public import HYM034.Foundation.Proofs.RealFourierOperations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def translateFourierCoeff (ξ : ℝ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  a k * unitRotation (k * ξ)

theorem translateFourierCoeff_weight (s ξ : ℝ) (a : ℤ → ℂ) (k : ℤ) :
    fourierWeight s (translateFourierCoeff ξ a) k = fourierWeight s a k := by
  simp [fourierWeight, translateFourierCoeff, norm_unitRotation]

theorem weightedFourierSummable_translate {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (ξ : ℝ) :
    WeightedFourierSummable s (translateFourierCoeff ξ a) := by
  change Summable (fun k => fourierWeight s (translateFourierCoeff ξ a) k)
  change Summable (fun k => fourierWeight s a k) at ha
  simpa only [translateFourierCoeff_weight] using ha

theorem fourierNorm_translate (s ξ : ℝ) (a : ℤ → ℂ) :
    fourierNorm s (translateFourierCoeff ξ a) = fourierNorm s a := by
  simp only [fourierNorm, translateFourierCoeff_weight]

theorem fourierSeries_translate (ξ : ℝ) (a : ℤ → ℂ) (x : ℝ) :
    fourierSeries (translateFourierCoeff ξ a) x = fourierSeries a (x + ξ) := by
  apply tsum_congr
  intro k
  simp only [translateFourierCoeff, mul_add, unitRotation_add]
  ring

theorem realFourierSeries_translate (ξ : ℝ) (a : ℤ → ℂ) (x : ℝ) :
    realFourierSeries (translateFourierCoeff ξ a) x = realFourierSeries a (x + ξ) :=
  congrArg Complex.re (fourierSeries_translate ξ a x)

theorem realFourierCoefficients_translate {a : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (ξ : ℝ) :
    RealFourierCoefficients (translateFourierCoeff ξ a) := by
  intro k
  simp only [translateFourierCoeff, Int.cast_neg, neg_mul, ha k, star_mul, star_unitRotation]
  ring

theorem planeFourierSeries_translate (ξ : ℝ) (a b : ℤ → ℂ) (x : ℝ) :
    planeFourierSeries (translateFourierCoeff ξ a) (translateFourierCoeff ξ b) x =
      planeFourierSeries a b (x + ξ) := by
  ext
  · exact realFourierSeries_translate ξ a x
  · exact realFourierSeries_translate ξ b x

end HYM034.Foundation.Construction
