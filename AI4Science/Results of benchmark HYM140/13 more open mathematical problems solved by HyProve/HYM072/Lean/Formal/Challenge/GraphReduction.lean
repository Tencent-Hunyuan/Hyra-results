import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
import Formal.GraphLabels

namespace HYM072
open Encoding

theorem graph_reduction_promised {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i, 0 ≤ c i)
    (K : ℕ) (γ : ℚ) (hk : 1 ≤ K) (hg : 0<γ) (hK : (∑ i,c i)/γ ≤ K)
    (h : Interaction) (hh : h.IsHermitian) (w : Bits) (z : GraphWire)
    (read : graphField.decode w = some z) (legal : legalGraph z)
    (hpos : 0 < evalCoeffs c w.length) (gap : 1/evalCoeffs c w.length ≤ z.2.2.2.value-z.2.2.1.value) :
    let k := copyCount K r w.length
    let y := graphCopies z w.length k
    let raw := rawCopies (evalCoeffs c) (copyCount K r) γ w
    graphField.decode raw = some y ∧ legalGraph y ∧
    wireGraphEnergy h y = k*wireGraphEnergy h z ∧
    (wireGraphEnergy h z ≤ (z.2.2.1.value:ℝ) → wireGraphEnergy h y ≤ (y.2.2.1.value:ℝ)) ∧
    ((z.2.2.2.value:ℝ) ≤ wireGraphEnergy h z → (y.2.2.2.value:ℝ) ≤ wireGraphEnergy h y) ∧
    1/γ ≤ y.2.2.2.value-y.2.2.1.value ∧ raw.length ≤ 40*(k*w.length)^2 := by
  sorry

end HYM072
