import Formal.SimulatorWriter

namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows PromiseKarp Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem rows_basic (z : OccWire) (i : Basic) : finalRows z (key i)=collected z (key i) := by
  sorry


theorem packet_basic (z : OccWire) (i : Basic) : packetBank z (key i)=collected z (key i) := by
  sorry


theorem graph_buffers (z : OccWire) :
    (packetBank z (workKey .chainBuffer)).reverse++(packetBank z (workKey .edgeBuffer)).reverse=(graphEdges z).flatMap edgeField.write := by
  sorry


theorem packet_parameters (z : OccWire) (tiles : availableTiles (countK z) (outerExp z) (finalRows z)) :
    let s := numericSimulation z; let K := countK z; let k := outerExp z
    scalarLayout.write (start (packetBank z))=s.offset.bits++s.scale.bits++s.error.bits ∧
    s.offset.value=correction K k z.2.1.length z.2.2.1.length ∧ s.scale.value=chainAlpha (chainScale K) ∧
    s.error.value=chainAlpha (chainScale K)*sourceGap z/16 := by
  sorry


theorem occurrence_graph_packet (Q : Polynomial ℕ) :
    ∃ f : Bits → Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ u : goodWire Q, f (occField.write u.val)=(numericSimulation u.val).bits := by
  sorry

end HYM072.AssemblyInput
