import Formal.SimulatorWriter

namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows PromiseKarp Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem simulator_packet_writer (layout : FieldLayout R) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    widths b B → value (b (workKey .total))≤B →
    ∃ s,Runs a (start b) s (P.eval B) ∧ s (work .result)=layout.write (start b)++unarySize (value (b (workKey .total)))++
      uint (value (b (workKey .num)))++(b (workKey .chainBuffer)).reverse++(b (workKey .edgeBuffer)).reverse := by
  sorry

end HYM072.AssemblyInput
