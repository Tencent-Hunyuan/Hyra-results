module

public import HYM034.Foundation.Proofs.FourierSummation
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def fourierPower (a : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => constantFourierCoeff 1
  | n + 1 => fourierConvolution a (fourierPower a n)

theorem weightedFourierSummable_power {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (n : ℕ) :
    WeightedFourierSummable s (fourierPower a n) := by
  induction n with
  | zero => exact weightedFourierSummable_constant s 1
  | succ n ih => exact weightedFourierSummable_convolution hs ha ih

theorem fourierNorm_power_le {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (n : ℕ) :
    fourierNorm s (fourierPower a n) ≤ fourierNorm s a ^ n := by
  induction n with
  | zero => simp [fourierPower, fourierNorm_constant]
  | succ n ih =>
    exact (fourierNorm_convolution hs ha (weightedFourierSummable_power hs ha n)).trans
      (by simpa only [pow_succ'] using mul_le_mul_of_nonneg_left ih (fourierNorm_nonneg s a))

theorem complexFourierSeries_power {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a)
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) (n : ℕ) :
    complexFourierSeries (fourierPower a n) z = complexFourierSeries a z ^ n := by
  induction n with
  | zero => simp [fourierPower, complexFourierSeries_constant]
  | succ n ih =>
    rw [fourierPower, complexFourierSeries_convolution ha
      (weightedFourierSummable_power hs ha n) hz, ih, pow_succ']

def fourierGeometric (a : ℤ → ℂ) : ℤ → ℂ := sumFourierCoeff (fourierPower a)

theorem summable_fourierNorm_power {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hsmall : fourierNorm s a < 1) :
    Summable (fun n : ℕ => fourierNorm s (fourierPower a n)) :=
  (summable_geometric_of_lt_one (fourierNorm_nonneg s a) hsmall).of_nonneg_of_le
    (fun _ => fourierNorm_nonneg _ _) (fourierNorm_power_le hs ha)

/-- The reciprocal is constructed by an absolutely convergent series in the
weighted coefficient space, with its full norm estimate. -/
theorem fourierGeometric_properties {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hsmall : fourierNorm s a < 1) :
    WeightedFourierSummable s (fourierGeometric a) ∧
      fourierNorm s (fourierGeometric a) ≤ (1 - fourierNorm s a)⁻¹ ∧
      (∀ z : ℂ, |2 * Real.pi * z.im| ≤ s →
        complexFourierSeries (fourierGeometric a) z = (1 - complexFourierSeries a z)⁻¹) := by
  have hp := weightedFourierSummable_power hs ha
  have hn := summable_fourierNorm_power hs ha hsmall
  refine ⟨weightedFourierSummable_sum hs hp hn, ?_, ?_⟩
  · calc
      _ ≤ ∑' n : ℕ, fourierNorm s (fourierPower a n) := fourierNorm_sum_le hs hp hn
      _ ≤ ∑' n : ℕ, fourierNorm s a ^ n :=
        hn.tsum_le_tsum (fourierNorm_power_le hs ha)
          (summable_geometric_of_lt_one (fourierNorm_nonneg s a) hsmall)
      _ = _ := tsum_geometric_of_lt_one (fourierNorm_nonneg s a) hsmall
  · intro z hz
    rw [fourierGeometric, complexFourierSeries_sum hp hn hz]
    simp_rw [complexFourierSeries_power hs ha hz]
    exact tsum_geometric_of_norm_lt_one ((complexFourierSeries_norm_le ha hz).trans_lt hsmall)

def fourierReciprocalNear (c : ℂ) (r : ℤ → ℂ) (k : ℤ) : ℂ :=
  c⁻¹ * fourierGeometric (fun j => -c⁻¹ * r j) k

/-- A denominator sufficiently close to a nonzero constant has a reciprocal
in the same weighted Fourier space. -/
theorem fourierReciprocalNear_properties {s : ℝ} {c : ℂ} {r : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : c ≠ 0) (hr : WeightedFourierSummable s r)
    (hsmall : fourierNorm s r < ‖c‖) :
    WeightedFourierSummable s (fourierReciprocalNear c r) ∧
      fourierNorm s (fourierReciprocalNear c r) ≤ (‖c‖ - fourierNorm s r)⁻¹ ∧
      (∀ z : ℂ, |2 * Real.pi * z.im| ≤ s →
        complexFourierSeries (fourierReciprocalNear c r) z =
          (c + complexFourierSeries r z)⁻¹) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have he : fourierNorm s (fun j => -c⁻¹ * r j) = fourierNorm s r / ‖c‖ := by
    rw [fourierNorm_const_mul]
    simp [div_eq_mul_inv, mul_comm]
  have hn : fourierNorm s (fun j => -c⁻¹ * r j) < 1 := by
    rw [he]
    exact (div_lt_one hcpos).mpr hsmall
  obtain ⟨hG, hGn, hGe⟩ := fourierGeometric_properties hs (weightedFourierSummable_const_mul hr _) hn
  refine ⟨weightedFourierSummable_const_mul hG c⁻¹, ?_, ?_⟩
  · change fourierNorm s (fun k => c⁻¹ * fourierGeometric (fun j => -c⁻¹ * r j) k) ≤ _
    rw [fourierNorm_const_mul, norm_inv]
    calc
      _ ≤ ‖c‖⁻¹ * (1 - fourierNorm s (fun j => -c⁻¹ * r j))⁻¹ :=
        mul_le_mul_of_nonneg_left hGn (by positivity)
      _ = _ := by rw [he]; field_simp
  · intro z hz
    change complexFourierSeries (fun k => c⁻¹ * fourierGeometric (fun j => -c⁻¹ * r j) k) z = _
    rw [complexFourierSeries_const_mul, hGe z hz, complexFourierSeries_const_mul]
    have heq : 1 - -c⁻¹ * complexFourierSeries r z =
        c⁻¹ * (c + complexFourierSeries r z) := by field_simp; ring
    rw [heq, mul_inv_rev, inv_inv]
    simp [hc, mul_comm]

end HYM034.Foundation.Construction
