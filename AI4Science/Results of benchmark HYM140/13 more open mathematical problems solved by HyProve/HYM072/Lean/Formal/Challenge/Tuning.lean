import Formal.Tuning

namespace HYM072

theorem positive_grid (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (hd : 0 < d) :
    ∃ a : ℕ, 0 < a ∧ x ≤ a/d ∧ (a:ℝ)/d ≤ x+1/d := by
  sorry


theorem axial_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 11) :
    |axialField y-axialField x| ≤ 270*(y-x) := by
  sorry


theorem axial_dyadic_grid (r : ℝ) (lo : -9/2 ≤ r) (hi : r ≤ 1) (k : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 11*2^k ∧ |axialField (a/(2:ℝ)^k)-r| ≤ 270/(2:ℝ)^k := by
  sorry


theorem transverse_dyadic_grid (θ : ℝ) (lo : 0 ≤ θ) (hi : θ ≤ 1) (k : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a ≤ (2^k)^2+1 ∧ |transverse (a/(2:ℝ)^k)-θ| ≤ 2/(2:ℝ)^k := by
  sorry


theorem gridSearch_correct (f : ℚ → ℚ) (r e : ℚ) (d n : ℕ)
    (h : ∃ a ≤ n, 0 < a ∧ |f ((a:ℚ)/d)-r| ≤ e) :
    ∃ a, gridSearch f r e d n = some a ∧ a ≤ n ∧ 0 < a ∧ |f ((a:ℚ)/d)-r| ≤ e := by
  sorry

end HYM072
