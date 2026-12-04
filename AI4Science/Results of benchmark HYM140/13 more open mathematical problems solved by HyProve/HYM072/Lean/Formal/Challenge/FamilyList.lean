import Formal.FamilyList

namespace HYM072
namespace FamilyTag
open BitArithmetic StackProgram Encoding LabelReader LabelList Polynomial ParserStage

theorem item_consumes (p : Bool) (d : ℕ) (ok : Bits → Bool) (n : ℕ) (w t : Bits)
    (h : residual p d ok n w=some t) : t.length<w.length := by
  sorry


theorem counted_tagged_execution (p : Bool) (d : ℕ) (okTag : Bits → Bool) (w n : Bits) (v : Ctl) (L : ℕ) (hw : w.length≤L) (hn : n.length≤L) :
    ∃ z j,j≤(listBudget p d).eval L ∧ Executes (listProgram p d okTag) ⟨v,tapes p w n []⟩ j z ∧
    listPost p n z (listResidual p d okTag (value n) w) := by
  sorry


theorem tagged_list_stage (p : Bool) (d : ℕ) (ok : Bits → Bool) : Nonempty (Stage (cursorStep p d ok)) := by
  sorry

end FamilyTag
end HYM072
