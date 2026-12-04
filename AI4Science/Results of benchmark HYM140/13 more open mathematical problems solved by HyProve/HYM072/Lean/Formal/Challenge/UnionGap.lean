import Model
import Formal.Promises

namespace HYM072
open Polynomial

theorem no_fixed_polynomial_for_union (p : ℝ[X]) (pPos : ∀ n : ℕ, 0<n → 0<p.eval (n:ℝ)) :
    ∃ k : ℕ, (gap k : ℝ) < 1/p.eval ((source k).length:ℝ) := by
  sorry

end HYM072
