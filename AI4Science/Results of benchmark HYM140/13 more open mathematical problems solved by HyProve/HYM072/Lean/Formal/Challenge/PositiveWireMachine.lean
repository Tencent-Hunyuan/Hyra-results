import Formal.PositiveWireMachine

namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords Polynomial

theorem positive_pin_machine (P : Polynomial ℕ) :
    ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ z : WeightedWire,f (weightedField.write z)=weightedField.write (compiledWire P z) := by
  sorry

end HYM072.PinRows
