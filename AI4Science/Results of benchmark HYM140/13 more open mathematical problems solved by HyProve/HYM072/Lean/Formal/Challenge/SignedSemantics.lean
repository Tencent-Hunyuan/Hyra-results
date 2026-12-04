import Formal.SignedSemantics

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Matrix
open scoped Kronecker

theorem represented_transverse (z : WeightedWire) {n : ℕ} (p : PauliListing n) (size : z.1=n)
    (single : valuesOf z.2.1=physicalFields p) (pair : valuesOf z.2.2.1=physicalBonds p) :
    transverseEnergy z=matrixGround (p.matrixWith negativeX) := by
  sorry


theorem negativeX_padding_ground {n : ℕ} (p : PauliListing n) (k : ℕ) :
    matrixGround ((p.pad k).matrixWith negativeX)=matrixGround (p.matrixWith negativeX) := by
  sorry


theorem row_weight (k : Kind) (n j d : ℕ) (e : Entry) (hd : 1≤d) :
    (k.record n d j e).1.value=weightValue k e.1.value d := by
  sorry


theorem signed_parameters (z : WeightedWire) (p : PauliListing z.1) (ff : physicalFields p=valuesOf z.2.1)
    (bb : physicalBonds p=valuesOf z.2.2.1) :
    p.bonds.length=z.2.2.1.length ∧ scaleAt z=signedScale p.bonds.length (isingBudget p) (WeightSummary.gap z) ∧
    shiftedAt z=antiferroShift p (scaleAt z) := by
  sorry

end HYM072.SignedTotals
