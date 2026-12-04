import Formal.SimulatorPacket

namespace HYM072
namespace PromiseKarp
open Encoding ParserStage BitArithmetic StackProgram Polynomial Turing

theorem occurrence_threshold_suffix_machine :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ (z : OccWire),legalOcc z → ∀ rest,
      g (occField.write z++rest)=z.2.2.2.1.bits++z.2.2.2.2.bits++rest := by
  sorry


theorem graph_simulator_postprocessing :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ (z : OccWire),legalOcc z → ∀ s : GraphSimulation,
      ∃ a b : Fraction,
        a.value=s.offset.value+s.scale.value*z.2.2.2.1.value+s.error.value ∧
        b.value=s.offset.value+s.scale.value*z.2.2.2.2.value-s.error.value ∧
        g (occField.write z++s.bits)=graphField.write (s.qubits+(occField.write z++s.bits).length,s.edges,a,b) := by
  sorry

end PromiseKarp
end HYM072
