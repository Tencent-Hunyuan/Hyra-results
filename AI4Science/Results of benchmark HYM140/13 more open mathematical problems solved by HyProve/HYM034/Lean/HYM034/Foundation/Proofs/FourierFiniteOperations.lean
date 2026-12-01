module

public import HYM034.Foundation.Proofs.FourierLimit

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem sumFourierCoeff_fintype {ι : Type*} [Fintype ι] (a : ι → ℤ → ℂ) :
    sumFourierCoeff a = fun k => ∑ i, a i k := by
  funext k
  unfold sumFourierCoeff
  exact tsum_fintype _

theorem weightedFourierSummable_finite_sum {ι : Type*} [Fintype ι]
    {s : ℝ} {a : ι → ℤ → ℂ} (hs : 0 ≤ s)
    (ha : ∀ i, WeightedFourierSummable s (a i)) :
    WeightedFourierSummable s (fun k => ∑ i, a i k) := by
  simpa only [sumFourierCoeff_fintype, tsum_fintype] using weightedFourierSummable_sum hs ha (hasSum_fintype _).summable

theorem fourierNorm_finite_sum {ι : Type*} [Fintype ι]
    {s : ℝ} {a : ι → ℤ → ℂ} (hs : 0 ≤ s)
    (ha : ∀ i, WeightedFourierSummable s (a i)) :
    fourierNorm s (fun k => ∑ i, a i k) ≤ ∑ i, fourierNorm s (a i) := by
  simpa only [sumFourierCoeff_fintype, tsum_fintype] using fourierNorm_sum_le hs ha (hasSum_fintype _).summable

theorem realFourierSeries_finite_sum {ι : Type*} [Fintype ι]
    {s : ℝ} {a : ι → ℤ → ℂ} (hs : 0 ≤ s)
    (ha : ∀ i, WeightedFourierSummable s (a i)) (x : ℝ) :
    realFourierSeries (fun k => ∑ i, a i k) x = ∑ i, realFourierSeries (a i) x := by
  simpa only [sumFourierCoeff_fintype, tsum_fintype] using realFourierSeries_sum hs ha (hasSum_fintype _).summable x

theorem realFourierCoefficients_finite_sum {ι : Type*} [Fintype ι]
    {a : ι → ℤ → ℂ} (ha : ∀ i, RealFourierCoefficients (a i)) :
    RealFourierCoefficients (fun k => ∑ i, a i k) := by
  intro k
  rw [star_sum]
  exact Finset.sum_congr rfl (fun i _ => ha i k)

theorem realFourierCoefficients_power {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a)
    (har : RealFourierCoefficients a) (n : ℕ) :
    RealFourierCoefficients (fourierPower a n) := by
  induction n with
  | zero => exact realFourierCoefficients_constant 1
  | succ n ih =>
      exact realFourierCoefficients_convolution hs ha
        (weightedFourierSummable_power hs ha n) har ih

theorem realFourierSeries_power {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a)
    (har : RealFourierCoefficients a) (n : ℕ) (x : ℝ) :
    realFourierSeries (fourierPower a n) x = (realFourierSeries a x) ^ n := by
  induction n with
  | zero => simp [fourierPower, realFourierSeries_constant]
  | succ n ih =>
      rw [fourierPower, realFourierSeries_convolution hs ha
        (weightedFourierSummable_power hs ha n) har
        (realFourierCoefficients_power hs ha har n), ih, pow_succ']

end HYM034.Foundation.Construction
