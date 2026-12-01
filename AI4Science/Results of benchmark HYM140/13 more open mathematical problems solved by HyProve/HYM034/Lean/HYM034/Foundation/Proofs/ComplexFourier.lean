module

public import HYM034.Foundation.Proofs.RotationCohomology
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set

namespace HYM034.Foundation.Construction

/-- The strip parameter is the exponential Fourier weight, so that the
geometric half-width is `s / (2 * π)`. -/
def fourierStrip (s : ℝ) : Set ℂ := {z | |2 * Real.pi * z.im| < s}

def fourierCharacter (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) : ℝ) * z)

def complexFourierSeries (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, a k * fourierCharacter k z

theorem isOpen_fourierStrip (s : ℝ) : IsOpen (fourierStrip s) := by
  exact isOpen_lt (by fun_prop) continuous_const

theorem fourierCharacter_real (k : ℤ) (x : ℝ) :
    fourierCharacter k x = unitRotation (k * x) := by
  unfold fourierCharacter unitRotation
  congr 1
  push_cast
  ring

theorem fourierCharacter_add (k : ℤ) (z w : ℂ) :
    fourierCharacter k (z + w) = fourierCharacter k z * fourierCharacter k w := by
  unfold fourierCharacter
  rw [mul_add, Complex.exp_add]

theorem norm_fourierCharacter (k : ℤ) (z : ℂ) :
    ‖fourierCharacter k z‖ = Real.exp (-(2 * Real.pi * (k : ℝ)) * z.im) := by
  simp [fourierCharacter, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem norm_fourierCharacter_le {s : ℝ} (k : ℤ) {z : ℂ}
    (hz : |2 * Real.pi * z.im| ≤ s) :
    ‖fourierCharacter k z‖ ≤ Real.exp (s * k.natAbs) := by
  rw [norm_fourierCharacter]
  apply Real.exp_le_exp.mpr
  calc
    -(2 * Real.pi * (k : ℝ)) * z.im ≤ |-(2 * Real.pi * (k : ℝ)) * z.im| :=
      le_abs_self _
    _ = |(k : ℝ)| * |2 * Real.pi * z.im| := by
      rw [show -(2 * Real.pi * (k : ℝ)) * z.im = -(k : ℝ) * (2 * Real.pi * z.im) by ring,
        abs_mul, abs_neg]
    _ ≤ |(k : ℝ)| * s := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = s * k.natAbs := by simp [mul_comm]

theorem weightedFourierSummable_complex_summable {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    Summable (fun k : ℤ => a k * fourierCharacter k z) := by
  apply ha.of_norm_bounded
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourierCharacter_le k hz) (norm_nonneg _)

theorem differentiableOn_complexFourierSeries {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) :
    DifferentiableOn ℂ (complexFourierSeries a) (fourierStrip s) := by
  apply Complex.differentiableOn_tsum_of_summable_norm ha
  · intro k
    unfold fourierCharacter
    fun_prop
  · exact isOpen_fourierStrip s
  · intro k z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierCharacter_le k hz.le) (norm_nonneg _)

theorem complexFourierSeries_real (a : ℤ → ℂ) (x : ℝ) :
    complexFourierSeries a x = fourierSeries a x := by
  apply tsum_congr
  intro k
  rw [fourierCharacter_real]

theorem complexFourierSeries_periodic (a : ℤ → ℂ) (z : ℂ) :
    complexFourierSeries a (z + 1) = complexFourierSeries a z := by
  apply tsum_congr
  intro k
  rw [fourierCharacter_add]
  have hk : fourierCharacter k 1 = 1 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_cast, fourierCharacter_real, mul_one]
    simpa [unitRotation] using (unitRotation_sub_int (k : ℝ) k).symm
  rw [hk, mul_one]

theorem complexFourierSeries_norm_le {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    ‖complexFourierSeries a z‖ ≤ ∑' k : ℤ, fourierWeight s a k := by
  exact (norm_tsum_le_tsum_norm (weightedFourierSummable_complex_summable ha hz).norm).trans
    ((weightedFourierSummable_complex_summable ha hz).norm.tsum_le_tsum
      (fun k => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_fourierCharacter_le k hz) (norm_nonneg _)) ha)

end HYM034.Foundation.Construction
