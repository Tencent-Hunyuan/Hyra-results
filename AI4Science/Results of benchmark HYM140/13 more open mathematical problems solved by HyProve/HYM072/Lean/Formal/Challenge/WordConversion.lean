import Formal.WordConversion

namespace HYM072
namespace WordWriter
open StackProgram Polynomial Turing

theorem convert_tally_writer {f : ℕ → ℕ} {g : ℕ → List Bool} (F : Writer (fun n => unary (f n)))
    (G : Converter g) (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) :
    Nonempty (Writer (fun n => g (f n))) := by
  sorry


theorem binary_word_converter : Nonempty (Converter Encoding.uint) := by
  sorry


theorem converter_polynomial_time {f : ℕ → List Bool} (F : Converter f) :
    Nonempty (TM2ComputableInPolyTime unary id f) := by
  sorry


theorem writer_converter {f : ℕ → List Bool} (F : Writer f) : Nonempty (Converter f) := by
  sorry

end WordWriter
end HYM072
