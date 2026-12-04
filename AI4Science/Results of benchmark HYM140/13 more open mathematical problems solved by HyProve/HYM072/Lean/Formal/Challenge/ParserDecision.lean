import Formal.ParserDecision

namespace HYM072
namespace ParserStage
open StackProgram LabelReader Turing Polynomial

theorem polynomial_output_stack [DecidableEq K] [Fintype K] [Fintype V] (p : Program K V) (input output : K)
    (v : V) (D : Polynomial ℕ) (f : Bits → Bits)
    (exec : ∀ w,∃ z j,j≤D.eval w.length ∧ Executes p ⟨v,Function.update (fun _ => []) input w⟩ j z ∧ z.tapes output=f w) :
    Nonempty (TM2ComputableInPolyTime id id f) := by
  sorry


theorem polynomial_flag_machine [DecidableEq K] [Fintype K] [Fintype V] (p : Program K V) (input : K) (v : V)
    (test : V → Bool) (D : Polynomial ℕ) (f : Bits → Bool)
    (exec : ∀ w : Bits,∃ z j,j≤D.eval w.length ∧ Executes p ⟨v,Function.update (fun _ => []) input w⟩ j z ∧ test z.state=f w) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => [f w])) := by
  sorry


theorem stage_predicate_machine (f : Cursor → Option Cursor) (a : Stage f) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => [(f (initial w)).isSome])) := by
  sorry

end ParserStage
end HYM072
