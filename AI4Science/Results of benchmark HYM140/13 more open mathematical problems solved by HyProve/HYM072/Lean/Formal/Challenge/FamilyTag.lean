import Formal.FamilyTag

namespace HYM072
namespace FamilyTag
open LabelReader StackProgram Encoding BitArithmetic

theorem tag_field_exact (d : ℕ) : (field d).Exact ∧ (field d).Lawful := by
  sorry


theorem labelled_item_reader (p : Bool) (d : ℕ) (allow : Bits → Bool) (w n : Bits) (s : Ctl) (L : ℕ)
    (hn : n.length≤L) (hw : w.length≤L) : ∃ z j,j≤(expression p).bounds.2.eval L+22*L+3*d+34 ∧
    Executes (labelled p d allow) ⟨s,mem p w n [] [] []⟩ j z ∧
    itemPost p n z (residual p d allow (value n) w) := by
  sorry

end FamilyTag
end HYM072
