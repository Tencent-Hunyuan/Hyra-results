import Formal.LabelList

namespace HYM072
namespace LabelList
open BitArithmetic StackProgram Encoding LabelReader Polynomial

theorem counted_labels_execution (p : Bool) (w n : Bits) (v : Ctl) (L : ℕ) (hw : w.length≤L) (hn : n.length≤L) :
    ∃ z j,j≤(budget p).eval L ∧ Executes (read p) ⟨v,tapes p w n []⟩ j z ∧
    match residual p (value n) w with
    | none => z.state=arithmetic.put CountedReader.bad
    | some t => z=⟨arithmetic.put CountedReader.clean,tapes p t n []⟩ := by
  sorry


theorem linear_label_list_matches_wire (n : ℕ) (w r : Bits) :
    residual false n w=some r ↔ ∃ xs,intField.list.read w=some (xs,r) ∧ xs.all (fun u => decide (u<n))=true := by
  sorry


theorem pair_label_list_matches_wire (n : ℕ) (w r : Bits) :
    residual true n w=some r ↔ ∃ xs,edgeField.list.read w=some (xs,r) ∧
      xs.all (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2))=true := by
  sorry

end LabelList
end HYM072
