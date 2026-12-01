module

public import HYM034.Foundation.Proofs.FourierSummation
public import HYM034.Foundation.Proofs.RationalDefect

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The real symmetry of the Fourier coefficients is preserved by an
absolutely summable family (and, algebraically, by any coefficientwise sum). -/
theorem realFourierCoefficients_sum {ι : Type*} {a : ι → ℤ → ℂ}
    (ha : ∀ i, RealFourierCoefficients (a i)) :
    RealFourierCoefficients (sumFourierCoeff a) := by
  intro k
  simp only [sumFourierCoeff, tsum_star]
  exact tsum_congr fun i => ha i k

theorem summable_complexFourierSeries_family {ι : Type*} {s : ℝ}
    {a : ι → ℤ → ℂ} (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i)))
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    Summable (fun i => complexFourierSeries (a i) z) := by
  have hp : Summable (fun p : ι × ℤ => a p.1 p.2 * fourierCharacter p.2 z) := by
    apply (summable_fourierWeight_family ha hn).of_norm_bounded
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierCharacter_le p.2 hz) (norm_nonneg _)
  exact hp.prod

theorem realFourierSeries_sum {ι : Type*} {s : ℝ} {a : ι → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i))) (x : ℝ) :
    realFourierSeries (sumFourierCoeff a) x = ∑' i, realFourierSeries (a i) x := by
  have hz : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  have h := complexFourierSeries_sum ha hn hz
  have hsum := summable_complexFourierSeries_family ha hn hz
  have hre := congrArg Complex.re h
  rw [Complex.re_tsum hsum] at hre
  simpa only [complexFourierSeries_real, realFourierSeries] using hre

theorem planeFourierSeries_hasSum {ι : Type*} {s : ℝ} {a b : ι → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hb : ∀ i, WeightedFourierSummable s (b i))
    (hna : Summable (fun i => fourierNorm s (a i)))
    (hnb : Summable (fun i => fourierNorm s (b i))) (x : ℝ) :
    HasSum (fun i => planeFourierSeries (a i) (b i) x)
      (planeFourierSeries (sumFourierCoeff a) (sumFourierCoeff b) x) := by
  have hz : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  have ha' := Complex.hasSum_re (summable_complexFourierSeries_family ha hna hz).hasSum
  have hb' := Complex.hasSum_re (summable_complexFourierSeries_family hb hnb hz).hasSum
  rw [← complexFourierSeries_sum ha hna hz] at ha'
  rw [← complexFourierSeries_sum hb hnb hz] at hb'
  simpa only [complexFourierSeries_real, realFourierSeries, planeFourierSeries] using ha'.prodMk hb'

theorem planeFourierSeries_partialSums_tendsto {s : ℝ} {a b : ℕ → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hb : ∀ i, WeightedFourierSummable s (b i))
    (hna : Summable (fun i => fourierNorm s (a i)))
    (hnb : Summable (fun i => fourierNorm s (b i))) (x : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, planeFourierSeries (a i) (b i) x)
      atTop (𝓝 (planeFourierSeries (sumFourierCoeff a) (sumFourierCoeff b) x)) :=
  (planeFourierSeries_hasSum hs ha hb hna hnb x).tendsto_sum_nat

/-- A Fourier series whose weighted norm tends to zero vanishes pointwise in
the limit; both coordinate norms are controlled, not just a finite sample. -/
theorem planeFourierSeries_tendsto_zero {s : ℝ} {a b : ℕ → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hb : ∀ i, WeightedFourierSummable s (b i))
    (hn : Tendsto (fun i => max (fourierNorm s (a i)) (fourierNorm s (b i))) atTop (𝓝 0))
    (x : ℝ) : Tendsto (fun i => planeFourierSeries (a i) (b i) x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => planeFourierSeries_norm_le hs (ha i) (hb i) x) hn

end HYM034.Foundation.Construction
