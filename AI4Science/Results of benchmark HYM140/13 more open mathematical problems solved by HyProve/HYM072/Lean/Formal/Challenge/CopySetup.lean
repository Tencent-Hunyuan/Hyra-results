import Formal.CopySetup

namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding Polynomial

theorem setup_copy_program (K r : ℕ) : ∃ a : Action Reg, ∃ P : Polynomial ℕ,∀ z : GraphWire,
    Runs a (initialStore z) (store (copyBase K r z) (edgeSource z) [] [] []) (P.eval (graphBytes z).length) := by
  sorry


theorem copies_word_value (K r : ℕ) (z : GraphWire) :
    value (copiesWord K r z)=copyCount K r (graphBytes z).length := by
  sorry

end CopyEdges
end HYM072
