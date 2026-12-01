module

public import HYM034.Foundation.Proofs.PlaneFourier
public import HYM034.Foundation.Proofs.FourierReality

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem realFourierCoefficients_derivative {a : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (n : ℕ) :
    RealFourierCoefficients (fourierDerivativeCoeff n a) := by
  intro k
  have hm : fourierMultiplier (-k) = star (fourierMultiplier k) := by
    simp [fourierMultiplier]
  simp only [fourierDerivativeCoeff, hm, ha k, star_mul, star_pow]
  exact mul_comm _ _

theorem planeFourierSeries_hasDerivAt {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (x : ℝ) : HasDerivAt (planeFourierSeries a b)
      (planeFourierSeries (fourierDerivativeCoeff 1 a) (fourierDerivativeCoeff 1 b) x) x := by
  have hda := ((realFourierSeries_contDiff hs ha).differentiable (by simp) x).hasDerivAt
  have hdb := ((realFourierSeries_contDiff hs hb).differentiable (by simp) x).hasDerivAt
  rw [realFourierSeries_deriv hs ha] at hda
  rw [realFourierSeries_deriv hs hb] at hdb
  exact hda.prodMk hdb

theorem planeFourierSeries_deriv {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (x : ℝ) : deriv (planeFourierSeries a b) x =
      planeFourierSeries (fourierDerivativeCoeff 1 a) (fourierDerivativeCoeff 1 b) x :=
  (planeFourierSeries_hasDerivAt hs ha hb x).deriv

theorem fourier_derivative_norm_max {s δ : ℝ} {a b : ℤ → ℂ}
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a)
    (hb : WeightedFourierSummable (s + δ) b) (n : ℕ) :
    max (fourierNorm s (fourierDerivativeCoeff n a)) (fourierNorm s (fourierDerivativeCoeff n b)) ≤
      fourierDerivativeBound n δ * max (fourierNorm (s + δ) a) (fourierNorm (s + δ) b) := by
  have hn : 0 ≤ fourierDerivativeBound n δ := by unfold fourierDerivativeBound; positivity
  apply max_le
  · exact (fourierDerivativeSum_bound n hδ ha).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hn)
  · exact (fourierDerivativeSum_bound n hδ hb).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)

end HYM034.Foundation.Construction
