module

public import HYM034.Foundation.Proofs.Diophantine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The unit complex number associated with an angle in turns. -/
def unitRotation (t : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * t : ℝ))

theorem unitRotation_sub_int (t : ℝ) (m : ℤ) :
    unitRotation (t - m) = unitRotation t := by
  have he : Complex.I * ((2 * Real.pi * (t - m) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) -
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  unfold unitRotation
  rw [he, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem norm_unitRotation_sub_one_lower {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖unitRotation t - 1‖ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have ha : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    nlinarith
  have hs := Real.mul_abs_le_abs_sin ha
  rw [abs_mul, abs_of_pos hπ] at hs
  have he : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [he] at hs
  rw [unitRotation, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring]
  rw [Real.norm_eq_abs, abs_mul]
  norm_num
  linarith

/-- The lower bound concerns the discrete difference operator, whose divisor
is `exp(2πiqξ) - 1`, rather than the divisor of a continuous-time flow. -/
theorem discrete_small_divisor_nat {ξ C : ℝ} {K : ℕ}
    (hB : DiophantineLowerBound ξ C K) (q : ℕ) (hq : 0 < q) :
    4 * C * q ≤ (q : ℝ) ^ K * ‖unitRotation (q * ξ) - 1‖ := by
  let m : ℤ := round ((q : ℝ) * ξ)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := norm_unitRotation_sub_one_lower (t := (q : ℝ) * ξ - m)
    (abs_sub_round ((q : ℝ) * ξ))
  rw [unitRotation_sub_int] at hl
  have hc := hB m q hq
  have he : ξ - (m : ℝ) / q = ((q : ℝ) * ξ - m) / q := by field_simp
  rw [he, abs_div, abs_of_pos hqr] at hc
  have hcq : C * q ≤ |(q : ℝ) * ξ - m| * (q : ℝ) ^ K := by
    calc
      C * q ≤ (|(q : ℝ) * ξ - m| / q * (q : ℝ) ^ K) * q :=
        mul_le_mul_of_nonneg_right hc hqr.le
      _ = |(q : ℝ) * ξ - m| * (q : ℝ) ^ K := by field_simp
  have hp := mul_le_mul_of_nonneg_left hl (pow_nonneg hqr.le K)
  nlinarith

theorem discrete_small_divisor_nat_ne_zero {ξ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (q : ℕ) (hq : 0 < q) :
    unitRotation (q * ξ) - 1 ≠ 0 := by
  intro he
  have hb := discrete_small_divisor_nat hB q hq
  rw [he, norm_zero, mul_zero] at hb
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith

theorem norm_unitRotation_neg_sub_one (t : ℝ) :
    ‖unitRotation (-t) - 1‖ = ‖unitRotation t - 1‖ := by
  simp only [unitRotation, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [mul_neg, neg_div, Real.sin_neg, mul_neg, norm_neg]

theorem discrete_small_divisor_int {ξ C : ℝ} {K : ℕ}
    (hB : DiophantineLowerBound ξ C K) (k : ℤ) (hk : k ≠ 0) :
    4 * C * k.natAbs ≤ (k.natAbs : ℝ) ^ K * ‖unitRotation (k * ξ) - 1‖ := by
  cases k with
  | ofNat q =>
    have hq : 0 < q := Nat.pos_of_ne_zero (fun he => hk (by simp [he]))
    simpa using discrete_small_divisor_nat hB q hq
  | negSucc q =>
    have h := discrete_small_divisor_nat hB (q + 1) (by omega)
    simpa only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
      Nat.cast_succ, neg_mul, norm_unitRotation_neg_sub_one] using! h

theorem discrete_small_divisor_int_ne_zero {ξ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (k : ℤ) (hk : k ≠ 0) :
    unitRotation (k * ξ) - 1 ≠ 0 := by
  intro he
  have hb := discrete_small_divisor_int hB k hk
  rw [he, norm_zero, mul_zero] at hb
  have hq : (0 : ℝ) < k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hk
  nlinarith

/-- The precise coefficient loss for the rotation difference equation. -/
theorem discrete_small_divisor_inverse_bound {ξ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (k : ℤ) (hk : k ≠ 0) :
    ‖(unitRotation (k * ξ) - 1)⁻¹‖ ≤ (k.natAbs : ℝ) ^ (K - 1) / (4 * C) := by
  have hq : (0 : ℝ) < k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hk
  have hn : 0 < ‖unitRotation (k * ξ) - 1‖ :=
    norm_pos_iff.mpr (discrete_small_divisor_int_ne_zero hC hB k hk)
  have hb := discrete_small_divisor_int hB k hk
  have hp : (k.natAbs : ℝ) ^ K = (k.natAbs : ℝ) ^ (K - 1) * k.natAbs := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    exact pow_succ _ _
  rw [hp] at hb
  have hbound : 4 * C ≤ (k.natAbs : ℝ) ^ (K - 1) * ‖unitRotation (k * ξ) - 1‖ := by
    nlinarith
  rw [norm_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ hn (by positivity : 0 < 4 * C)).mpr
  simpa only [one_mul] using hbound

end HYM034.Foundation.Construction
