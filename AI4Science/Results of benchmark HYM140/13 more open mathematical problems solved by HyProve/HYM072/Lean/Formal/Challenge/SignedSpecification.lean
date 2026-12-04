import Formal.SignedSpecification

namespace HYM072.SignedTotals
open Encoding WeightSummary WeightedRecords PinRows

theorem signed_records (z : WeightedWire) (p : PauliListing z.1)
    (ff : physicalFields p=valuesOf z.2.1) (bb : physicalBonds p=valuesOf z.2.2.1) : MediatorRecords z p := by
  sorry

end HYM072.SignedTotals
