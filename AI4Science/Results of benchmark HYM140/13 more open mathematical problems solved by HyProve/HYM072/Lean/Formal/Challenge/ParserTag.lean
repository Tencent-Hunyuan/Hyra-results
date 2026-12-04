import Formal.ParserTag

namespace HYM072
namespace ParserStage
open StackProgram LabelReader BitArithmetic Turing Polynomial

theorem tagged_program_machine [DecidableEq K] [Fintype K] (p : Program K Ctl) (input : K)
    (D : Polynomial ℕ) (f : Bits → Bool)
    (exec : ∀ w : Bits,∃ z j,j≤D.eval w.length ∧ Executes p ⟨good,Function.update (fun _ => []) input w⟩ j z ∧ (!z.state.1.1)=f w) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => f w::w)) := by
  sorry


theorem tagged_stage_machine (f : Cursor → Option Cursor) (a : Stage f) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => (f (initial w)).isSome::w)) := by
  sorry

end ParserStage
end HYM072
