import Formal.PinCells

namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary Polynomial

theorem pinned_ancilla_list : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n W m B : ℕ) (t : Bits),
    (∀ i,(b i).length≤B) → t.length≤B → n≤B → m≤B → (wordNat W).length≤B →
    value (b .times)=n → value (b .scale)=W → b .tmp=[] →
    Runs a (clean (pinProgress n W b 0) t (wordNat m)) (clean (pinProgress n W b m) t []) (P.eval B) := by
  sorry

end HYM072.PinRows
