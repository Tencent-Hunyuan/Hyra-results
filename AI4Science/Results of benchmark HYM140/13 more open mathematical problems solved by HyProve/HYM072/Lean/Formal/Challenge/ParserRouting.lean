import Formal.ParserRouting

namespace HYM072
namespace ParserStage
open StackProgram LabelReader Polynomial

theorem stage_from_program [DecidableEq K] [Fintype K] (r : Routing K) (f : Cursor → Option Cursor)
    (p : Program K Ctl) (D : Polynomial ℕ) (exec : ∀ c N,bounded c N →
      ∃ z j,j≤D.eval N ∧ Executes p ⟨good,r.input c⟩ j z ∧
      match f c with | none => z.state=bad | some d => z.state=good ∧ r.output c z.tapes=d ∧ bounded d N) :
    Nonempty (Stage f) := by
  sorry

end ParserStage
end HYM072
