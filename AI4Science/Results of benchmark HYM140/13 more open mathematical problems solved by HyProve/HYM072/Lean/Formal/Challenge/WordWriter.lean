import Formal.WordWriter

namespace HYM072
namespace WordWriter
open StackProgram Polynomial

theorem constant_word_writer (bits : List Bool) : Nonempty (Writer (fun _ => bits)) := by
  sorry


theorem append_word_writers {f g : ℕ → List Bool} (F : Writer f) (G : Writer g) :
    Nonempty (Writer (fun n => f n ++ g n)) := by
  sorry


theorem unary_input_writer : Nonempty (Writer unary) := by
  sorry

end WordWriter
end HYM072
