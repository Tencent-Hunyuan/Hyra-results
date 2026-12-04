import Formal.LocalRounding

namespace HYM072
open Matrix

theorem nearest_dyadic_error (k : ℕ) (x : ℚ) :
    |valueDyadic k (nearestNumerator k x)-x|≤1/(2*(2:ℚ)^k) := by
  sorry


theorem clipped_symmetric_matrix (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b, H a b=H b a)
    (off : ∀ a b, a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k) (u : ℕ) :
    let z := approximateNumerator approx u
    (∀ a b, z a b=z b a) ∧ (∀ a b, a≠b → z a b≤0) ∧
    ∀ a b, |(valueDyadic u (z a b):ℝ)-H a b|<1/(2:ℝ)^u := by
  sorry


theorem scaled_local_integer (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin 4) :
    (2:ℚ)^coinPrecision r u v*selectLocal M r u v t H a b=selectNumerator M r u v t H a b ∧
    Even (selectNumerator M r u v t H a b) := by
  sorry

end HYM072
