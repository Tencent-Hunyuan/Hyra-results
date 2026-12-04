import Formal.DensePacket

namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem dense_bytes (z : TIMWire) : timField.write z=unarySize z.1++secT z := by
  sorry


theorem dense_counts (z : Input) : z.val.1≤(input z).length ∧ z.val.2.2.2.1.length≤(input z).length := by
  sorry


theorem dense_packet_encoding (z : Input) :
    weightedField.write (denseOutput z.val)=unarySize (denseOutput z.val).1++((b4 z.val .leftOut).reverse++limits z.val) := by
  sorry


theorem dense_ising_machine : ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ z : Input,f (input z)=weightedField.write (denseOutput z.val) := by
  sorry

end HYM072.DenseRows
