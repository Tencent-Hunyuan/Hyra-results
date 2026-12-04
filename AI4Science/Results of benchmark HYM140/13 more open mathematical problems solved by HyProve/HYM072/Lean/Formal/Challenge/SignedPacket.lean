import Formal.SignedPacket

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem signed_packet_bytes (z : WeightedWire) : weightedField.write (signedOutput z)=unarySize (signedOutput z).1++wireBody z := by
  sorry


theorem signed_collect (z : WeightedWire) :
    straightEval collectRows (clean (lastBase z) (thresholds z) [])=some (ready z) := by
  sorry


theorem signed_raw_machine : ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ z : WeightedWire,f (weightedField.write z)=weightedField.write (signedOutput z) := by
  sorry

end HYM072.SignedTotals
