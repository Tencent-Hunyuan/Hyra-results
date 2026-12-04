import Formal.Rounding

namespace HYM072


theorem corrected_raw_bound (f : List Bool → List Bool) (D : ℕ → ℝ)
    (hD : ∀ n, 0 ≤ D n) (K : ℕ)
    (h : ∀ w : List Bool, 0 < w.length →
      ((f w).length : ℝ) ≤ K * ((w.length : ℝ)+1)^3 * (D w.length)^2) :
    ∃ K' : ℕ, ∀ w : List Bool,
      ((f w).length : ℝ) ≤ K' * ((w.length : ℝ)+1)^3 * (1+D w.length)^2 := by
  sorry

theorem scale_error_budget (m : ℕ) (g : ℚ) (hg : 0 < g) :
    1 ≤ occurrenceScale m g ∧ (8*m : ℚ) ≤ occurrenceScale m g * g := by
  sorry

theorem repetition_error (s : ℕ) (w : ℚ) (hw : 0 ≤ w) :
    |(repeats s w : ℚ) - s*w| ≤ 1/2 := by
  sorry

theorem output_thresholds (m : ℕ) (a b : ℚ) (hg : a < b) :
    let s : ℚ := occurrenceScale m (b-a)
    3/4 * (b-a) ≤ (s*b-m) - (s*a+m) := by
  sorry

end HYM072
