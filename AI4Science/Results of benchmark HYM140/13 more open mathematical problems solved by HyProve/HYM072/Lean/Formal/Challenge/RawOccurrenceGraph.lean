import Formal.RawOccurrenceGraph

namespace HYM072
open Encoding

theorem occurrence_exact : occField.Exact := by
  sorry


theorem occurrence_wire_counts (w : Bits) (z : OccWire) (read : occField.decode w=some z) :
    1 ≤ w.length ∧ z.1 ≤ w.length ∧ z.2.1.length+z.2.2.1.length ≤ w.length := by
  sorry


theorem parsed_work_energy (z : OccWire) :
    let as := linearLabels z.1 z.2.1
    let es := pairLabels z.1 z.2.2.1
    occurrenceEnergy z=matrixGround (workTerms as.get+pairTerms (fun i => (es.get i).1) (fun i => (es.get i).2)) := by
  sorry


theorem raw_occurrence_reduction (R : ℕ → ℚ) (mono : Monotone R) (rpos : ∀ i, 0 < i → 1 ≤ R i) (w : Bits) :
    ∃ y, graphField.decode (rawOccurrenceGraph R w)=some y ∧ legalGraph y ∧
      1/occurrenceTarget R y.1 ≤ y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, occField.decode w=some z → legalOcc z → 1/R w.length ≤ z.2.2.2.2.value-z.2.2.2.1.value →
        y=simulateWire w.length z ∧ (occurrenceEnergy z ≤ z.2.2.2.1.value → wireGraphEnergy fixedInteraction y ≤ y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ) ≤ occurrenceEnergy z → (y.2.2.2.value:ℝ) ≤ wireGraphEnergy fixedInteraction y) := by
  sorry

end HYM072
