import Formal.PortCounts

namespace HYM072

theorem integer_field_remainder (R : ℚ) (lo : -100 ≤ R) (hi : R ≤ 211/2) :
    -9/2 ≤ portRemainder R ∧ portRemainder R ≤ 1 ∧
      portPositive R ≤ 84 ∧ portNegative R ≤ 18 ∧
      (portPositive R = 0 ∨ portNegative R = 0) := by
  sorry


theorem rational_pin_counts (a d e : ℕ) (hd : 0 < d) :
    let t : ℚ := a/d
    let M : ℕ := e*d^2
    ((2*e*d*a : ℕ) : ℚ) = 2*M*t ∧
      (pinZCount a d e : ℚ) = 4*M*(t^2-1-3*t/2) := by
  sorry


theorem dyadic_pin_resources (a k j : ℕ) :
    let d : ℕ := 2^k
    let e : ℕ := 2^(j+7)
    let t := (a:ℚ)/d
    let M : ℕ := e*d^2
    M = 2^(j+7+2*k) ∧ 100/(M*(1+t^2)) ≤ 1/((2:ℚ)^j) ∧
      (pinZCount a d e).natAbs ≤ 4*e*(a^2+d^2)+6*e*d*a := by
  sorry

end HYM072
