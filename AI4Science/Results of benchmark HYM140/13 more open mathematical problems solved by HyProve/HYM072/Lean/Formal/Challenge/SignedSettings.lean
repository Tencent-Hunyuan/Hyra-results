import Formal.SignedSettings

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem scale_word_value (z : WeightedWire) :
    scaleWord.eval (valAt (clean (massBase z) (thresholds z) []))=scaleAt z := by
  sorry


theorem read_signed_scale (z : WeightedWire) :
    straightEval setScale (clean (massBase z) (thresholds z) [])=some (clean (scaledBase z) (thresholds z) []) := by
  sorry


theorem signed_limits_encoded (z : WeightedWire) (upper : Bool) :
    let s := clean (scaledBase z) (thresholds z) []
    (limitWords upper).layout.write s=(fracLimit z upper).bits ∧ (fracLimit z upper).value=
      (if upper then z.2.2.2.2.value-shiftedAt z-WeightSummary.gap z/4 else z.2.2.2.1.value-shiftedAt z+WeightSummary.gap z/4) := by
  sorry


theorem start_signed_output (z : WeightedWire) :
    straightEval beginEmit (clean (scaledBase z) (thresholds z) [])=
      some (clean (emitBase z) ((fieldsIn z).flatMap (code false)++rightSection z) (wordNat (fieldsIn z).length)) := by
  sorry

end HYM072.SignedTotals
