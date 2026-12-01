module

public import HYM034.Foundation.Proofs.Multiplier
public import Mathlib.NumberTheory.Niven
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem norm_multiplier : ‖multiplier‖ = 1 := by
  have h := multiplier_normSq
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg multiplier]

def rotationNumber : ℝ := multiplier.arg / (2 * Real.pi)

theorem multiplier_arg : multiplier.arg = -Real.arccos (3 / 4) := by
  have hi : multiplier.im < 0 := by
    norm_num [multiplier]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
  rw [Complex.arg_of_im_neg hi, norm_multiplier]
  norm_num [multiplier]

/-- Identification with the exact rotation number used in the written proof. -/
theorem rotationNumber_formula : rotationNumber = -Real.arccos (3 / 4) / (2 * Real.pi) := by
  rw [rotationNumber, multiplier_arg]

theorem exp_rotationNumber :
    Complex.exp ((2 * Real.pi * rotationNumber : ℝ) * Complex.I) = multiplier := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  have he : 2 * Real.pi * rotationNumber = multiplier.arg := by
    unfold rotationNumber
    field_simp
  rw [he]
  simpa only [norm_multiplier, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I multiplier

/-- The rotation number is irrational because no positive power of the
actual multiplier is one; no numerical approximation to its angle is used. -/
theorem irrational_rotationNumber : Irrational rotationNumber := by
  rintro ⟨q, hq⟩
  have he : Complex.exp (((2 * q : ℚ) : ℂ) * Real.pi * Complex.I) = multiplier := by
    rw [← exp_rotationNumber, ← hq]
    congr 1
    push_cast
    ring
  have hr := Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den (2 * q)
  rw [he] at hr
  exact multiplier_pow_ne_one _ (Nat.mul_pos (by omega) (2 * q).den_pos) hr

/-- The two logarithms used in the written proof have no nontrivial integral
linear relation. A quantitative lower bound for these forms is separate. -/
theorem logarithm_integer_independence (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    (p : ℂ) * Complex.log multiplier + (q : ℂ) * Complex.log (-1) ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.log_im, zero_mul, add_zero, Complex.zero_im,
    Complex.arg_neg_one] at hi
  by_cases hp : p = 0
  · subst p
    have hq : q ≠ 0 := hpq.resolve_left (by simp)
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    simp only [Int.cast_zero, zero_mul, zero_add] at hi
    exact (mul_ne_zero hqr Real.pi_ne_zero) hi
  · have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    apply irrational_rotationNumber.ne_rational (-q) (2 * p)
    unfold rotationNumber
    push_cast
    apply (div_eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (mul_ne_zero (by norm_num) hpr)).mpr
    nlinarith [hi]

end HYM034.Foundation.Construction
