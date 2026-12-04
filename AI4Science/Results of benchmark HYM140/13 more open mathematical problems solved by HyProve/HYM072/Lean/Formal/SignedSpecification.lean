import Formal.SignedSemantics
namespace HYM072.SignedTotals
open Encoding WeightSummary WeightedRecords PinRows

def MediatorRecords (z : WeightedWire) (p : PauliListing z.1) :=
  let y := (antiferroListing p (scaleAt z)).pad (inputSize z)
  (signedOutput z).1=z.1+p.bonds.length+inputSize z ∧
  valuesOf (signedOutput z).2.1=physicalFields y ∧ valuesOf (signedOutput z).2.2.1=physicalBonds y
end HYM072.SignedTotals
