import Formal.Occurrences

namespace HYM072

open scoped Matrix.Norms.L2Operator

theorem term_norm_le {n : ℕ} (t : Term n) : ‖t.matrix‖ ≤ 5/4 := by
  sorry

theorem occurrence_rounding_norm {n : ℕ} (s : ℕ) (xs : List (ℚ × Term n))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) :
    ‖occMatrix (expandTerms s xs) - s • weightedMatrix xs‖ ≤ 5/8 * xs.length := by
  sorry

theorem occurrence_ground_error {n : ℕ} (s : ℕ) (hs : 0 < s) (xs : List (ℚ × Term n))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) :
    |ground (Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) (occMatrix (expandTerms s xs))) -
      s * ground (Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) (weightedMatrix xs))| ≤ 5/8 * xs.length := by
  sorry

end HYM072
