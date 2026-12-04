import Formal.Promises

namespace HYM072
open Filter Polynomial

theorem replication_gap {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i, 0 ≤ c i)
    (γ g : ℚ) (hγ : 0 < γ) (K L : ℕ) (hK : (∑ i, c i)/γ ≤ K)
    (hS : 0 < evalCoeffs c L) (hg : 1/evalCoeffs c L ≤ g) :
    1/γ ≤ (copyCount K r L : ℚ)*g := by
  sorry


theorem target_dominates_leading {d : ℕ} (c : Fin (d+1) → ℚ)
    (hn : ∀ i, 0 ≤ c i) (L : ℕ) (hL : 1 ≤ L) :
    c (Fin.last d) ≤ evalCoeffs c L := by
  sorry


theorem instancewise_gap_iff (g : ℚ) :
    (∃ P : ℕ, 0 < P ∧ 1/(P : ℚ) ≤ g) ↔ 0 < g := by
  sorry


theorem fixed_hidden_gap_lower_bound (p : ℝ[X]) (hp : ∀ n : ℕ, 0 < n → 0 < p.eval (n : ℝ)) :
    ∃ γ : ℚ, 0 < γ ∧ ∀ n : ℕ, 0 < n → (γ : ℝ) ≤ p.eval (n : ℝ) := by
  sorry

end HYM072
