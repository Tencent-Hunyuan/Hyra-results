import Formal.LabelReader

namespace HYM072
namespace LabelReader
open BitArithmetic StackProgram Encoding

theorem uint_on_raw (w : Bits) :
    ∃ (ok : Bool) (r ds : Bits) (j : ℕ),j≤8*w.length+6 ∧
    Executes UIntReader.read ⟨UIntReader.start,UIntReader.tapes w [] []⟩ j
      ⟨UIntReader.payloadState ok none,UIntReader.tapes r [] ds⟩ ∧
    match readUInt w with
    | none => ok=false
    | some (n,t) => ok=true ∧ ds=(payload n).reverse ∧ r=t := by
  sorry


theorem decoded_bounds (r : Bits) (i : ℕ) (w : Bits) (h : readUInt w=some (i,r)) :
    r.length<w.length ∧ (payload i).reverse.length≤w.length := by
  sorry


theorem label_reader_execution (p : Bool) (w n : Bits) (s : Ctl) (L : ℕ) (hn : n.length≤L) (hw : w.length≤L) :
    ∃ z j,j≤(expression p).bounds.2.eval L+22*L+30 ∧ Executes (read p) ⟨s,mem p w n [] [] []⟩ j z ∧
      match residual p (value n) w with
      | none => z.state=arithmetic.put CountedReader.bad
      | some t => z=⟨arithmetic.put CountedReader.clean,mem p t n [] [] []⟩ := by
  sorry


theorem label_reader_consumes (p : Bool) (n : ℕ) (w r : Bits) (h : residual p n w=some r) : r.length<w.length := by
  sorry

end LabelReader
end HYM072
