import Formal.SignedBudget

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem full_sums (z : WeightedWire) : 0<(complete z).den ∧
    (complete z).massValue=absSum z.2.1+absSum z.2.2.1 ∧ (complete z).negValue=negativeSum z.2.2.1 := by
  sorry


theorem raw_count (b : Base) (k : ℕ) (rest : Bits) :
    straightEval beforeBonds (clean b (uint k++rest) [])=some (clean b rest (wordNat k)) := by
  sorry


theorem mass_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text:R) (weightedField.write z)) (clean (massBase z) (thresholds z) []) (P.eval (inputSize z)) := by
  sorry

end HYM072.SignedTotals
