import Formal.PinInputMachine

namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightSummary WeightedRecords Polynomial

theorem split_fields (z : WeightedWire) :
    sectionBytes z=uint (fieldsIn z).length++((fieldsIn z).flatMap (code false)++rightSection z) := by
  sorry


theorem split_bonds (z : WeightedWire) :
    rightSection z=uint z.2.2.1.length++(z.2.2.1.flatMap (code true)++thresholds z) := by
  sorry


theorem stages {l r : List (Instruction R)} {x y z : Store R} (h : straightEval l x=some y)
    (k : straightEval r y=some z) : straightEval (l++r) x=some z := by
  sorry


theorem weighted_header_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text:R) (weightedField.write z))
      (clean (afterSingles (firstRows z) z.1 []) ((fieldsIn z).flatMap (code false)++rightSection z) (wordNat (fieldsIn z).length))
      (P.eval (inputSize z)) := by
  sorry


theorem pin_input_program : ∃ a : Action R,∃ F : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text:R) (weightedField.write z))
      (clean (readRows z) (thresholds z) []) (F.eval (inputSize z)) := by
  sorry

end HYM072.PinRows
