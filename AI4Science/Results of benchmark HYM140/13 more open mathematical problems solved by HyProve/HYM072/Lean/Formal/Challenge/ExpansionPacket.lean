import Formal.ExpansionPacket

namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

theorem expanded_single_fields (xs : List (Fraction × ℕ)) (s : ℕ) :
    expandedCount s (liftedSingles xs)=(repeatedLabels s xs).length ∧
    expandedBytes false s (liftedSingles xs)=(repeatedLabels s xs).flatMap intField.write := by
  sorry


theorem expanded_pair_fields (xs : List Entry) (s : ℕ) :
    expandedCount s xs=(repeatedLabels s xs).length ∧ expandedBytes true s xs=(repeatedLabels s xs).flatMap edgeField.write := by
  sorry


theorem expanded_wire_writer (z : WeightedWire) :
    occField.write (expandedWire z (inputSize z))=unarySize (max (inputSize z) 2)++expandedBody z := by
  sorry


theorem expansion_packet_program : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (z : WeightedWire) (rb : ℚ) (B : ℕ),
    inputSize z≤B → (∀ i,(clean (endRight z rb) (thresholds z) [] i).length≤B) →
    ∃ t,Runs a (clean (endRight z rb) (thresholds z) []) t (P.eval B) ∧
      t (.aux .out)=occField.write (expandedWire z (inputSize z)) := by
  sorry

end HYM072.WeightSummary
