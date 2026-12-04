import Formal.PinScan

namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightedRecords WeightSummary Polynomial

theorem selected_field_step : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (t : Bits) (e : Entry) (n B : ℕ) (xs : List Entry),
    value (b .times)=n → b .tmp=[] → (∀ i,(parts false (afterSingles b n xs) t e i).length≤B) →
    Runs a (parts false (afterSingles b n xs) t e) (parts false (afterSingles b n (xs++[e])) t e) (P.eval B) := by
  sorry


theorem cross_record_width (n j : ℕ) (e : Entry) :
    (code true (crossRecord n j e)).length≤(code false e).length+2*(n+j+1)+13 := by
  sorry

end HYM072.PinRows
