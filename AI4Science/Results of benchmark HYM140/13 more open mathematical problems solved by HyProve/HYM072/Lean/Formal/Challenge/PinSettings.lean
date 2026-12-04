import Formal.PinSettings

namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinArithmetic Polynomial

theorem read_pin_weight (z : WeightedWire) (bound : WordExpr R) (limit : ℕ)
    (eq : bound.eval (valAt (clean (readRows z) (thresholds z) []))=limit) :
    straightEval (setPin bound) (clean (readRows z) (thresholds z) [])=some (clean (pinBase z limit) (thresholds z) []) := by
  sorry


theorem pin_limits_encoded (z : WeightedWire) (limit : ℕ) (upper : Bool) :
    (selectedThreshold upper).layout.write (clean (pinBase z limit) (thresholds z) [])=(outThreshold z limit upper).bits ∧
    (outThreshold z limit upper).value=(if upper then z.2.2.2.2.value-WeightSummary.gap z/8 else z.2.2.2.1.value+WeightSummary.gap z/8)-5/4*weightAt z limit*numActive z := by
  sorry


theorem stage_pin_limits (z : WeightedWire) (limit : ℕ) :
    straightEval preparePins (clean (pinBase z limit) (thresholds z) [])=
      some (clean (pinProgress z.1 (weightAt z limit) (limitsBase z limit) 0) (thresholds z) (wordNat (numActive z))) := by
  sorry

end HYM072.PinRows
