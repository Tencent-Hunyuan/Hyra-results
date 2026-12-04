import Formal.CopyBlocks

namespace HYM072
namespace CopyEdges
open RegisterAction StackProgram BitArithmetic Encoding Polynomial

theorem all_copy_blocks_program :
    ∃ a : Action Reg,∃ P : Polynomial ℕ,∀ (base : Aux → Bits) (es : List EdgeLabel) (tail text : Bits) (k B : ℕ),
    (∀ r,(base r).length≤B) → tail.length≤B → text.length≤B → k≤B → 0<k → value (base .size)≤B →
    es.length≤B → (∀ e∈es,e.1≤B ∧ e.2≤B) → base .source=es.flatMap edgeField.write++tail →
    value (base .edgeCount)=es.length → value (base .rounds)=k →
    Runs a (store base text [] [] [])
      (store (Function.update base .rounds []) tail [] (offsets (base .size) k) (blocks (value (base .size)) es k).reverse)
      (P.eval B) := by
  sorry

end CopyEdges
end HYM072
