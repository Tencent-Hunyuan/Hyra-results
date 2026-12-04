import Formal.DenseSemantics

namespace HYM072.DenseRows
open Encoding WeightSummary WeightedRecords PinRows Matrix

theorem anchor_listing_energy (z : TIMWire) :
    matrixGround ((logicalListing z).matrixWith negativeX)=z.energy := by
  sorry


theorem dense_records (z : Input) :
    let p := (logicalListing z.val).pad (input z).length
    valuesOf (denseOutput z.val).2.1=physicalFields p ∧ valuesOf (denseOutput z.val).2.2.1=physicalBonds p := by
  sorry


theorem dense_anchoring_exact (z : Input) : transverseEnergy (denseOutput z.val)=z.val.energy := by
  sorry

end HYM072.DenseRows
