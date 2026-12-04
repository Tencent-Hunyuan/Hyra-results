import Formal.CopyEdges

namespace HYM072
namespace CopyEdges
open RegisterAction StackProgram BitArithmetic Encoding Polynomial

theorem encoded_bound (offset B : ℕ) (es : List EdgeLabel) (off : offset≤B)
    (bound : ∀ e∈es,e.1≤B ∧ e.2≤B) : (encoded offset es).length≤es.length*(8*B+6) := by
  sorry


theorem translated_edge_list_program :
    ∃ a : Action Reg,∃ P : Polynomial ℕ,∀ (base : Aux → Bits) (es : List EdgeLabel) (tail offset acc count : Bits) (B : ℕ),
    (∀ k,(base k).length≤B) → (es.flatMap edgeField.write++tail).length≤B → acc.length≤B → offset.length≤B →
    count.length≤B → value offset≤B → es.length≤B → (∀ e∈es,e.1≤B ∧ e.2≤B) → value count=es.length →
    Runs a (store base (es.flatMap edgeField.write++tail) count offset acc)
      (store base tail [] offset ((encoded (value offset) es).reverse++acc)) (P.eval B) := by
  sorry

end CopyEdges
end HYM072
