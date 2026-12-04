import Formal.PinSemantics

namespace HYM072.PinRows
open Encoding WeightSummary WeightedRecords PinArithmetic Polynomial

theorem ground_from_records {n : ℕ} (p : PauliListing n) (xs : List (Fraction × ℕ)) (ps : List (Fraction × EdgeLabel)) (a b : Fraction)
    (single : valuesOf xs=physicalFields p) (pairs : valuesOf ps=physicalBonds p) :
    weightedEnergy (n,xs,ps,a,b)=weightedEnergy (p.wire a.value b.value) := by
  sorry


theorem source_labels (z : WeightedWire)
    (one : ∀ e∈z.2.1,e.2<z.1) (two : ∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2) :
    physicalFields (sourceListing z)=valuesOf z.2.1 ∧ physicalBonds (sourceListing z)=valuesOf z.2.2.1 := by
  sorry


theorem kept_labels (z : WeightedWire) (p : PauliListing z.1) (single : physicalFields p=valuesOf z.2.1) :
    valuesOf (keptFields z)=physicalFields p.dropZeroFields ∧ numActive z=p.dropZeroFields.fields.length := by
  sorry


theorem pin_records (z : WeightedWire) (p : PauliListing z.1) (L : ℕ)
    (single : physicalFields p=valuesOf z.2.1) (pairs : physicalBonds p=valuesOf z.2.2.1) :
    let y := p.dropZeroFields
    let w := ((pinListing y (weightAt z L)).pad (inputSize z))
    valuesOf (keptFields z++pinFields z.1 (weightAt z L) (numActive z))=physicalFields w ∧
    valuesOf (z.2.2.1++crossBonds z)=physicalBonds w := by
  sorry

end HYM072.PinRows
