import Formal.Anchors

namespace HYM072
variable {S mA mP mN : ℕ}

theorem pin_edges_distinct : Function.Injective (@pinEndpoints S mA mP mN) := by
  sorry


theorem pin_counts :
    Fintype.card (PinZero S mA mP) + Fintype.card (PinOne S mN) = 2*S+(mA+mP+mN) ∧
    Fintype.card (PinEdges S mA mP mN) = S^2+S*(mA+mP+mN) := by
  sorry


theorem wrong_anchor_violations (z : PinZero S mA mP → Bool) (o : PinOne S mN → Bool)
    (h : (∃ i, z i = true) ∨ ∃ j, o j = false) :
    S ≤ (violatedPins z o).card := by
  sorry

end HYM072
