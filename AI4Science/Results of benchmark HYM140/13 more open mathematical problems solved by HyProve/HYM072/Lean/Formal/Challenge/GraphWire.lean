import Formal.GraphWire

namespace HYM072
open Encoding

theorem graph_check_correct (z : GraphWire) : graphCheck z = true ↔ legalGraph z := by
  sorry


theorem graph_copy_legality (z : GraphWire) (hz : legalGraph z) (L k : ℕ) (hk : 0<k) :
    legalGraph (graphCopies z L k) ∧ (graphCopies z L k).2.1.length = k*z.2.1.length := by
  sorry


theorem graph_raw_normalization {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i, 0 ≤ c i)
    (K : ℕ) (γ : ℚ) (hk : 1 ≤ K) (hg : 0<γ) (hK : (∑ i,c i)/γ ≤ K)
    (hpos : ∀ n, 0 < n → 0 < evalCoeffs c n) (w : Bits) :
    ∃ z, graphField.decode (rawCopies (evalCoeffs c) (copyCount K r) γ w) = some z ∧
      legalGraph z ∧ 1/γ ≤ z.2.2.2.value-z.2.2.1.value := by
  sorry

end HYM072
