module

public import HYM034.Foundation.Proofs.Diophantine
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- An elementary, uniform rational-approximation bound for the square root
of two. This is not a bound for the multiplier's rotation number. -/
theorem sqrt_two_diophantine : DiophantineLowerBound (Real.sqrt 2) (1 / 5) 2 := by
  intro p q hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hslt : Real.sqrt 2 < 2 := by nlinarith
  have hz : (2 : ℤ) * (q : ℤ) ^ 2 - p ^ 2 ≠ 0 := by
    intro hz
    have hzR : (2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = 0 := by exact_mod_cast hz
    have hquot : ((p : ℝ) / q) ^ 2 = (2 : ℝ) := by
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 (ne_of_gt hqR))).mpr
      nlinarith
    have hfactor : (Real.sqrt 2 - (p : ℝ) / q) * (Real.sqrt 2 + (p : ℝ) / q) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfactor with h | h
    · exact irrational_sqrt_two.ne_rational p q (sub_eq_zero.mp h)
    · apply irrational_sqrt_two.ne_rational (-p) q
      push_cast
      rw [neg_div]
      linarith
  have hi : (1 : ℤ) ≤ |(2 : ℤ) * (q : ℤ) ^ 2 - p ^ 2| := by
    have := abs_pos.mpr hz
    omega
  have hir : (1 : ℝ) ≤ |(2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := by exact_mod_cast hi
  by_cases hlarge : 1 ≤ |Real.sqrt 2 - (p : ℝ) / q|
  · nlinarith [sq_nonneg ((q : ℝ) - 1)]
  · have hsmall : |Real.sqrt 2 - (p : ℝ) / q| < 1 := lt_of_not_ge hlarge
    have hr : |(p : ℝ) / q| ≤ 1 + Real.sqrt 2 := by
      calc
        _ = |((p : ℝ) / q - Real.sqrt 2) + Real.sqrt 2| := by congr 1; ring
        _ ≤ |(p : ℝ) / q - Real.sqrt 2| + |Real.sqrt 2| := abs_add_le _ _
        _ ≤ 1 + Real.sqrt 2 := by rw [abs_sub_comm, abs_of_nonneg hs0]; linarith
    have hp : |Real.sqrt 2 + (p : ℝ) / q| ≤ 5 := by
      have := abs_add_le (Real.sqrt 2) ((p : ℝ) / q)
      rw [abs_of_nonneg hs0] at this
      linarith
    have heq : (2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2 =
        (Real.sqrt 2 - (p : ℝ) / q) * (Real.sqrt 2 + (p : ℝ) / q) * (q : ℝ) ^ 2 := by
      field_simp
      nlinarith [hs2]
    rw [heq, abs_mul, abs_mul, abs_pow, abs_of_nonneg hqR.le] at hir
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (abs_nonneg (Real.sqrt 2 - (p : ℝ) / q)))
      (sq_nonneg (q : ℝ))
    nlinarith

end HYM034.Foundation.Construction
