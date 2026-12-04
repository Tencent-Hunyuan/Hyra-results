import Formal.PromisePolynomial

namespace HYM072
open Polynomial

theorem natural_majorant_bound (p : ℚ[X]) (n : ℕ) :
    p.eval (n:ℚ) ≤ (↑((naturalMajorant p).eval n):ℚ) := by
  sorry


theorem integer_values_rational_coeffs (p : ℝ[X])
    (values : ∀ n : ℕ, 0<n → ∃ z : ℤ, p.eval (n:ℝ)=(z:ℝ)) :
    ∃ q : ℚ[X], q.map (Rat.castHom ℝ)=p := by
  sorry

end HYM072
