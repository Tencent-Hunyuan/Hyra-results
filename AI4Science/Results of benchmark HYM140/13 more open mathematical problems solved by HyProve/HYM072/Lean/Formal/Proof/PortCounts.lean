import Formal.PortCounts
import Mathlib.Tactic
namespace HYM072

theorem integer_field_remainder (R : ℚ) (lo : -100 ≤ R) (hi : R ≤ 211/2) :
    -9/2 ≤ portRemainder R ∧ portRemainder R ≤ 1 ∧
      portPositive R ≤ 84 ∧ portNegative R ≤ 18 ∧
      (portPositive R = 0 ∨ portNegative R = 0) := by
  have h₁ : portPositive R ≤ 84 := Nat.ceil_le.mpr (by norm_num; linarith)
  have h₂ : portNegative R ≤ 18 := Nat.ceil_le.mpr (by norm_num; linarith)
  by_cases hp : 1 < R
  · have hneg : portNegative R = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    have h := Nat.le_ceil ((R-1)/(5/4))
    have h' := Nat.ceil_lt_add_one (show 0 ≤ (R-1)/(5/4) by linarith)
    change _ ≤ (portPositive R:ℚ) at h
    change (portPositive R:ℚ) < _ at h'
    simp only [portRemainder,hneg,Nat.cast_zero,mul_zero,zero_div,add_zero]
    exact ⟨by linarith,by linarith,h₁,by decide,Or.inr trivial⟩
  · have hpos : portPositive R = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    by_cases hn : R < -9/2
    · have h := Nat.le_ceil ((-9/2-R)/(11/2))
      have h' := Nat.ceil_lt_add_one (show 0 ≤ (-9/2-R)/(11/2) by linarith)
      change _ ≤ (portNegative R:ℚ) at h
      change (portNegative R:ℚ) < _ at h'
      simp only [portRemainder,hpos,Nat.cast_zero,mul_zero,zero_div,sub_zero]
      exact ⟨by linarith,by linarith,by decide,h₂,Or.inl trivial⟩
    · have hneg : portNegative R = 0 := Nat.ceil_eq_zero.mpr (by linarith)
      simp [portRemainder,hpos,hneg]; exact ⟨by linarith,by linarith⟩

theorem rational_pin_counts (a d e : ℕ) (hd : 0 < d) :
    let t : ℚ := a/d
    let M : ℕ := e*d^2
    ((2*e*d*a : ℕ) : ℚ) = 2*M*t ∧
      (pinZCount a d e : ℚ) = 4*M*(t^2-1-3*t/2) := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  dsimp only
  unfold pinZCount
  push_cast
  constructor <;> field_simp <;> ring

theorem dyadic_pin_resources (a k j : ℕ) :
    let d : ℕ := 2^k
    let e : ℕ := 2^(j+7)
    let t := (a:ℚ)/d
    let M : ℕ := e*d^2
    M = 2^(j+7+2*k) ∧ 100/(M*(1+t^2)) ≤ 1/((2:ℚ)^j) ∧
      (pinZCount a d e).natAbs ≤ 4*e*(a^2+d^2)+6*e*d*a := by
  dsimp only
  refine ⟨by rw [pow_add (2:ℕ) (j+7) (2*k),pow_mul'],?_,?_⟩
  · push_cast
    have hc : (1:ℚ) ≤ (2:ℚ)^k := one_le_pow₀ (by norm_num)
    have ht : (1:ℚ) ≤ 1+((a:ℚ)/2^k)^2 := by nlinarith [sq_nonneg ((a:ℚ)/2^k)]
    have hp : (0:ℚ) < 2^j := by positivity
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    rw [pow_add]
    have h₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc (n:=2)) ht
    nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  · unfold pinZCount
    apply (Int.natAbs_sub_le ..).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have h : ((a:ℤ)^2-((2^k:ℕ):ℤ)^2).natAbs ≤ a^2+(2^k)^2 := by
      calc
        _ = (((a^2:ℕ):ℤ)-(((2^k)^2:ℕ):ℤ)).natAbs := by push_cast; rfl
        _ ≤ _ := Int.natAbs_sub_le ((a^2:ℕ):ℤ) ((((2^k)^2:ℕ):ℤ))
    gcongr <;> norm_num
end HYM072
