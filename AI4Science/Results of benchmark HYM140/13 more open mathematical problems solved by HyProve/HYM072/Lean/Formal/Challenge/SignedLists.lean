import Formal.SignedLists

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem signed_record_width (k : Kind) (n d j B : ℕ) (e : Entry)
    (raw : (code k.inputPair e).length≤B) (nodes : n≤B) (index : j≤B) (scale : (wordNat d).length≤B) :
    (code k.outputPair (k.record n d j e)).length≤30*(B+1) := by
  sorry


theorem signed_list_writer (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n d B : ℕ) (xs : List Entry) (rest cnt : Bits),
    n≤B → value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code p)++rest).length≤B →
    (∀ i,(b i).length≤B) → value (b .times)=n → b .scale=wordNat d → b .tmp=[] →
    Runs a (clean (progress p b n d []) (xs.flatMap (code p)++rest) cnt) (clean (progress p b n d xs) rest []) (P.eval B) := by
  sorry

end HYM072.SignedTotals
