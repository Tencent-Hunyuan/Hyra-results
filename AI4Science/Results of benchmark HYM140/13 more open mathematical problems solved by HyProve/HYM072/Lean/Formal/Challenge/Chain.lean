import Formal.Chain

namespace HYM072

theorem physical_chain_fibres (L : ℝ) (p r : Bool) (i j : Fin 4) :
    rawFibre L (bitValue p) (bitValue r) i j =
    (chainEdges p r i j : ℝ) - (if i=j then L*((1-2*bitValue (cBit i))+(1-2*bitValue (dBit i))) else 0) := by
  sorry


theorem chain_field_range (L : ℝ) (hL : 100 ≤ L) :
    0 < etaU L ∧ etaU L < 2 ∧ 0 < etaV L ∧ etaV L < 2 := by
  sorry

end HYM072
