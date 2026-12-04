import Formal.SignedScan

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem record_sums_program (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (xs : List Entry) (t cnt : Bits)
    (b : Base) (s : Sums) (B : ℕ), value cnt=xs.length → cnt.length≤B → xs.length≤B →
    (xs.flatMap (code p)++t).length≤B → (∀ i,(b i).length≤B) → s.height≤2^B → b .tmp=[] →
    Runs a (clean (store b s) (xs.flatMap (code p)++t) cnt) (clean (store b (accum s p xs)) t []) (P.eval B) := by
  sorry

end HYM072.SignedTotals
