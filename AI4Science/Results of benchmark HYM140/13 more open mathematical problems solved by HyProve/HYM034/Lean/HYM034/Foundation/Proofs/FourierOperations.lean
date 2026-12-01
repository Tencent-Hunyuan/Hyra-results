module

public import HYM034.Foundation.Proofs.FourierProducts

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def constantFourierCoeff (c : ℂ) (k : ℤ) : ℂ := if k = 0 then c else 0

theorem weightedFourierSummable_mono {s t : ℝ} {a : ℤ → ℂ}
    (hst : s ≤ t) (ha : WeightedFourierSummable t a) : WeightedFourierSummable s a := by
  apply ha.of_nonneg_of_le
  · intro k
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · intro k
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))) (norm_nonneg _)

theorem weightedFourierSummable_add {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    WeightedFourierSummable s (fun k => a k + b k) := by
  apply (ha.add hb).of_nonneg_of_le
  · intro k
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · intro k
    change ‖a k + b k‖ * Real.exp (s * k.natAbs) ≤ _
    simpa only [add_mul, fourierWeight] using
      mul_le_mul_of_nonneg_right (norm_add_le (a k) (b k)) (Real.exp_pos (s * k.natAbs)).le

theorem weightedFourierSummable_const_mul {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (c : ℂ) :
    WeightedFourierSummable s (fun k => c * a k) := by
  change Summable (fun k : ℤ => ‖c * a k‖ * Real.exp (s * k.natAbs))
  simp_rw [norm_mul, mul_assoc]
  exact ha.mul_left ‖c‖

theorem weightedFourierSummable_constant (s : ℝ) (c : ℂ) :
    WeightedFourierSummable s (constantFourierCoeff c) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [fourierWeight, constantFourierCoeff, hk]

theorem complexFourierSeries_add {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    complexFourierSeries (fun k => a k + b k) z =
      complexFourierSeries a z + complexFourierSeries b z := by
  unfold complexFourierSeries
  simp only [add_mul]
  exact (weightedFourierSummable_complex_summable ha hz).tsum_add
    (weightedFourierSummable_complex_summable hb hz)

theorem complexFourierSeries_const_mul (c : ℂ) (a : ℤ → ℂ) (z : ℂ) :
    complexFourierSeries (fun k => c * a k) z = c * complexFourierSeries a z := by
  simp only [complexFourierSeries, mul_assoc, tsum_mul_left]

theorem complexFourierSeries_constant (c z : ℂ) :
    complexFourierSeries (constantFourierCoeff c) z = c := by
  simp [complexFourierSeries, constantFourierCoeff, fourierCharacter, ite_mul]

end HYM034.Foundation.Construction
