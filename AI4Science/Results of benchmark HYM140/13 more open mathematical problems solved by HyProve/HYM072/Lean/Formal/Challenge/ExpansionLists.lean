import Formal.ExpansionSections

namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

theorem both_expansion_lists (RB RG : Polynomial ℚ) (bc : nonnegativeCoeffs RB) :
    ∃ a : Action R, ∃ P : Polynomial ℕ,∀ z : WeightedWire,
    let N := inputSize z
    let rb := RB.eval (N:ℚ)
    admissibleWeights z N rb (RG.eval (N:ℚ))=true →
    Runs a (Function.update (fun _ => []) (.text : R) (weightedField.write z))
      (clean (endRight z rb) (thresholds z) []) (P.eval N) := by
  sorry

end HYM072.WeightSummary
