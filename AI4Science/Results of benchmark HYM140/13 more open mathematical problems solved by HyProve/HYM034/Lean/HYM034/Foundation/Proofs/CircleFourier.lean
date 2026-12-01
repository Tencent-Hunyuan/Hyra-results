module

public import HYM034.Foundation.Proofs.RealFourierUniqueness

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def singleFourierCoeff (j : ℤ) (c : ℂ) (k : ℤ) : ℂ := if k = j then c else 0

theorem weightedFourierSummable_single (s : ℝ) (j : ℤ) (c : ℂ) :
    WeightedFourierSummable s (singleFourierCoeff j c) := by
  apply summable_of_ne_finset_zero (s := {j})
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [fourierWeight, singleFourierCoeff, hk]

theorem fourierNorm_single (s : ℝ) (j : ℤ) (c : ℂ) :
    fourierNorm s (singleFourierCoeff j c) = ‖c‖ * Real.exp (s * j.natAbs) := by
  unfold fourierNorm
  rw [tsum_eq_single j (fun k hk => by simp [fourierWeight, singleFourierCoeff, hk])]
  simp [fourierWeight, singleFourierCoeff]

theorem fourierSeries_single (j : ℤ) (c : ℂ) (x : ℝ) :
    fourierSeries (singleFourierCoeff j c) x = c * unitRotation ((j : ℝ) * x) := by
  unfold fourierSeries
  rw [tsum_eq_single j (fun k hk => by simp [singleFourierCoeff, hk])]
  simp [singleFourierCoeff]

def cosFourierCoeff (r : ℝ) (k : ℤ) : ℂ :=
  singleFourierCoeff 1 (r / 2) k + singleFourierCoeff (-1) (r / 2) k

def sinFourierCoeff (r : ℝ) (k : ℤ) : ℂ :=
  singleFourierCoeff 1 (-(r / 2) * Complex.I) k + singleFourierCoeff (-1) ((r / 2) * Complex.I) k

theorem weightedFourierSummable_cos (s r : ℝ) : WeightedFourierSummable s (cosFourierCoeff r) :=
  weightedFourierSummable_add (weightedFourierSummable_single _ _ _) (weightedFourierSummable_single _ _ _)

theorem weightedFourierSummable_sin (s r : ℝ) : WeightedFourierSummable s (sinFourierCoeff r) :=
  weightedFourierSummable_add (weightedFourierSummable_single _ _ _) (weightedFourierSummable_single _ _ _)

theorem realFourierCoefficients_cos (r : ℝ) : RealFourierCoefficients (cosFourierCoeff r) := by
  intro k
  by_cases hk : k = 1
  · simp [cosFourierCoeff, singleFourierCoeff, hk]
  by_cases hk' : k = -1
  · simp [cosFourierCoeff, singleFourierCoeff, hk']
  have hn : -k ≠ 1 := by omega
  have hn' : -k ≠ -1 := by omega
  simp [cosFourierCoeff, singleFourierCoeff, hk, hk', hn, hn']

theorem realFourierCoefficients_sin (r : ℝ) : RealFourierCoefficients (sinFourierCoeff r) := by
  intro k
  by_cases hk : k = 1
  · simp [sinFourierCoeff, singleFourierCoeff, hk]
  by_cases hk' : k = -1
  · simp [sinFourierCoeff, singleFourierCoeff, hk']
  have hn : -k ≠ 1 := by omega
  have hn' : -k ≠ -1 := by omega
  simp [sinFourierCoeff, singleFourierCoeff, hk, hk', hn, hn']

theorem realFourierSeries_cos (r x : ℝ) : realFourierSeries (cosFourierCoeff r) x = r * Real.cos (2 * Real.pi * x) := by
  unfold cosFourierCoeff
  rw [realFourierSeries_add (s := 0) (by norm_num) (weightedFourierSummable_single _ _ _) (weightedFourierSummable_single _ _ _)]
  simp only [realFourierSeries, fourierSeries_single]
  simp [unitRotation, Complex.exp_re, Complex.exp_im]
  ring

theorem realFourierSeries_sin (r x : ℝ) : realFourierSeries (sinFourierCoeff r) x = r * Real.sin (2 * Real.pi * x) := by
  unfold sinFourierCoeff
  rw [realFourierSeries_add (s := 0) (by norm_num) (weightedFourierSummable_single _ _ _) (weightedFourierSummable_single _ _ _)]
  simp only [realFourierSeries, fourierSeries_single]
  simp [unitRotation, Complex.exp_re, Complex.exp_im]
  ring

theorem fourierNorm_cos_le (s r : ℝ) : fourierNorm s (cosFourierCoeff r) ≤ |r| * Real.exp s := by
  have h := fourierNorm_add (weightedFourierSummable_single s 1 ((r : ℂ) / 2))
    (weightedFourierSummable_single s (-1) ((r : ℂ) / 2))
  rw [fourierNorm_single, fourierNorm_single] at h
  norm_num at h
  change fourierNorm s (fun k => singleFourierCoeff 1 ((r : ℂ) / 2) k + singleFourierCoeff (-1) ((r : ℂ) / 2) k) ≤ _
  linarith

theorem fourierNorm_sin_le (s r : ℝ) : fourierNorm s (sinFourierCoeff r) ≤ |r| * Real.exp s := by
  have h := fourierNorm_add (weightedFourierSummable_single s 1 (-((r : ℂ) / 2) * Complex.I))
    (weightedFourierSummable_single s (-1) (((r : ℂ) / 2) * Complex.I))
  rw [fourierNorm_single, fourierNorm_single] at h
  norm_num at h
  change fourierNorm s (fun k => singleFourierCoeff 1 (-((r : ℂ) / 2) * Complex.I) k + singleFourierCoeff (-1) (((r : ℂ) / 2) * Complex.I) k) ≤ _
  simp only [neg_mul] at *
  linarith

theorem planeFourierSeries_circle (r x : ℝ) :
    planeFourierSeries (cosFourierCoeff r) (sinFourierCoeff r) x =
      (r * Real.cos (2 * Real.pi * x), r * Real.sin (2 * Real.pi * x)) := by
  ext
  · exact realFourierSeries_cos r x
  · exact realFourierSeries_sin r x

end HYM034.Foundation.Construction
