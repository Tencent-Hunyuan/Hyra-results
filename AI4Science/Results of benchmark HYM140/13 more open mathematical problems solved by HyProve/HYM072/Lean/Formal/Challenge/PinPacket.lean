import Formal.PinPacket

namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightSummary WeightedRecords Polynomial

theorem pin_wire_bytes (z : WeightedWire) (L : ℕ) :
    weightedField.write (encodedOutput z L)=
      unarySize (if numActive z=0 then z.1 else z.1+numActive z+inputSize z)++
      (if numActive z=0 then sectionBytes z else pinBody z L) := by
  sorry


theorem pin_packet_writer : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (z : WeightedWire) (L B : ℕ),
    (∀ i,(clean (finished z L) (thresholds z) [] i).length≤B) → inputSize z≤B →
    ∃ t,Runs a (clean (finished z L) (thresholds z) []) t (P.eval B) ∧ t (.aux .out)=weightedField.write (encodedOutput z L) := by
  sorry

end HYM072.PinRows
