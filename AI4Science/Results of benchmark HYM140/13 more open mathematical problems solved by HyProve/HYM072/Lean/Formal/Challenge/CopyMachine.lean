import Formal.CopyMachine

namespace HYM072
namespace CopyEdges
open RegisterAction StackProgram BitArithmetic Encoding Polynomial

theorem legal_copy_machine (K r : ℕ) (hk : 0<K) :
    ∃ f : Bits → Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ z : GraphWire,legalGraph z →
      f (graphBytes z)=graphField.write (graphCopies z (graphBytes z).length (copyCount K r (graphBytes z).length)) := by
  sorry

end CopyEdges
end HYM072
