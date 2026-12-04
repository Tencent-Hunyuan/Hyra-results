import Formal.TallyArithmetic

namespace HYM072
namespace WordWriter
open StackProgram Polynomial

theorem repeat_word_writer {f : ℕ → ℕ} {g : ℕ → List Bool} (F : Writer (fun n => unary (f n)))
    (G : Writer g) (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) :
    Nonempty (Writer (fun n => repeatWord (f n) (g n))) := by
  sorry


theorem product_tally_writer {f g : ℕ → ℕ} (F : Writer (fun n => unary (f n)))
    (G : Writer (fun n => unary (g n))) (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) :
    Nonempty (Writer (fun n => unary (f n*g n))) := by
  sorry


theorem polynomial_tally_writer {f : ℕ → ℕ} (F : Writer (fun n => unary (f n)))
    (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) (P : Polynomial ℕ) :
    Nonempty (Writer (fun n => unary (P.eval (f n)))) := by
  sorry


theorem positive_length_writer : Nonempty (Writer (fun n => unary (max 1 n))) := by
  sorry

end WordWriter
end HYM072
