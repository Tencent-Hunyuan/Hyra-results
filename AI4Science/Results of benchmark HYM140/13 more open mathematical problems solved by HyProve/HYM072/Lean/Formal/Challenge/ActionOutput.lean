import Formal.ActionOutput

namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader
variable {R : Type} [DecidableEq R]

theorem store_binary_result {W : Type} [Fintype W] [DecidableEq W] (dest : R) (p : Program (Port R W) (Control Bool))
    (s : Store R) (out : Bits) (C : ℕ)
    (exec : Within p ⟨packBit none,bank s []⟩ C ⟨packBit none,bank s out⟩) :
    Runs (Action.storeResult dest p) s (Function.update s dest out) (C+3*(s dest).length+8*out.length+6) := by
  sorry


theorem set_expression_register (dest : R) (e : WordExpr R) (s : Store R) (L : ℕ) (h : ∀ i,(s i).length≤L) :
    Runs (Action.setExpr dest e) s (Function.update s dest (e.digits s))
      (e.bounds.2.eval L+3*(s dest).length+8*(e.digits s).length+6) := by
  sorry


theorem set_format_register {f : Store R → Bits} (dest : R) (F : FieldWriter R f) (s : Store R) (L : ℕ) (h : ∀ i,(s i).length≤L) :
    Runs (Action.format dest F) s (Function.update s dest (f s)) (F.time.eval L+3*(s dest).length+8*(f s).length+6) := by
  sorry


theorem pour_register (source : R) (ks : List R) (nd : ks.Nodup) (ne : source∉ks) (s : Store R) :
    Runs (Action.pour source ks) s (Function.update (prefixed ks (s source).reverse s) source []) ((s source).length*(ks.length+3)+2) := by
  sorry

end RegisterAction
end HYM072
