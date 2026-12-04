import Formal.ThresholdMachine

namespace HYM072
namespace WordWriter
open StackProgram Polynomial Encoding Turing

theorem clear_threshold_denominators (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) :
    ∃ (D : ℕ) (P : Polynomial ℕ), 0<D ∧ ∀ n : ℕ, (↑(P.eval n):ℚ)=D*Q.eval (n:ℚ) := by
  sorry


theorem encoded_threshold_machine (P : Polynomial ℕ) (D K : ℕ) :
    Nonempty (TM2ComputableInPolyTime unary id (thresholdBits P D K)) := by
  sorry


theorem exact_size_threshold_algorithm (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q)
    (hq : ∀ n : ℕ, 0<n → 1≤Q.eval (n:ℚ)) (K : ℕ) :
    ∃ bits : ℕ → List Bool, Nonempty (TM2ComputableInPolyTime unary id bits) ∧
      ∀ n, decodeThresholds (bits n)=some (lengthThresholds (fun L : ℕ => Q.eval (L:ℚ)) K n) := by
  sorry

end WordWriter
end HYM072
