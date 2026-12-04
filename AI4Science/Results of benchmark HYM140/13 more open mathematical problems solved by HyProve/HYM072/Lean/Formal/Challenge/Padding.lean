import Formal.Padding

namespace HYM072
open Matrix
open scoped Kronecker
variable {n : ℕ}

theorem term_padding (k : ℕ) (t : Term n) : (t.pad k).matrix = padMatrix k t.matrix := by
  sorry


theorem occurrences_padded (k : ℕ) (xs : List (Term n)) :
    occMatrix (xs.map (Term.pad k)) = padMatrix k (occMatrix xs) := by
  sorry


theorem rounded_padded_energy (k s : ℕ) (hs : 0 < s) (xs : List (ℚ × Term n))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) :
    |matrixGround (occMatrix ((expandTerms s xs).map (Term.pad k))) -
      s*matrixGround (weightedMatrix xs)| ≤ 5/8*xs.length := by
  sorry

end HYM072
