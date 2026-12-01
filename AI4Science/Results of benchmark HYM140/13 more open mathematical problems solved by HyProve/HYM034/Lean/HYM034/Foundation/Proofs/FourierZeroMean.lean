module

public import HYM034.Foundation.Proofs.FourierMean
public import HYM034.Foundation.Proofs.RealRotationCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def zeroMeanCoeff (a : ℤ → ℂ) (k : ℤ) : ℂ := if k = 0 then 0 else a k

@[simp] theorem zeroMeanCoeff_zero (a : ℤ → ℂ) : zeroMeanCoeff a 0 = 0 := by
  simp [zeroMeanCoeff]

theorem fourierWeight_zeroMean_le (s : ℝ) (a : ℤ → ℂ) (k : ℤ) :
    fourierWeight s (zeroMeanCoeff a) k ≤ fourierWeight s a k := by
  by_cases hk : k = 0
  · simp only [fourierWeight, zeroMeanCoeff, ite_eq_left hk, norm_zero, zero_mul]
    positivity
  · simp [fourierWeight, zeroMeanCoeff, hk]

theorem weightedFourierSummable_zeroMean {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) : WeightedFourierSummable s (zeroMeanCoeff a) :=
  ha.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fourierWeight_zeroMean_le s a)

theorem fourierNorm_zeroMean_le {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) : fourierNorm s (zeroMeanCoeff a) ≤ fourierNorm s a :=
  (weightedFourierSummable_zeroMean ha).tsum_le_tsum (fourierWeight_zeroMean_le s a) ha

theorem realFourierCoefficients_zeroMean {a : ℤ → ℂ} (ha : RealFourierCoefficients a) :
    RealFourierCoefficients (zeroMeanCoeff a) := by
  intro k
  by_cases hk : k = 0
  · simp [hk, zeroMeanCoeff]
  · simp [zeroMeanCoeff, hk, ha k]

theorem complexFourierSeries_zeroMean {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    complexFourierSeries (zeroMeanCoeff a) z = complexFourierSeries a z - a 0 := by
  have hcoeff : a = (fun k => zeroMeanCoeff a k + constantFourierCoeff (a 0) k) := by
    funext k
    by_cases hk : k = 0 <;> simp [zeroMeanCoeff, constantFourierCoeff, hk]
  have he := complexFourierSeries_add (weightedFourierSummable_zeroMean ha)
    (weightedFourierSummable_constant s (a 0)) hz
  rw [← hcoeff, complexFourierSeries_constant] at he
  linear_combination -he

end HYM034.Foundation.Construction
