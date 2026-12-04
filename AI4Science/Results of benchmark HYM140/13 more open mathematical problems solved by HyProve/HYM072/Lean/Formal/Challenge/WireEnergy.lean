import Formal.WireEnergy

namespace HYM072
open Encoding

theorem expanded_wire_energy (z : WeightedWire) (N : ℕ) (rb rg : ℚ)
    (h : admissibleWeights z N rb rg = true) :
    let m := z.2.1.length+z.2.2.1.length
    let s := occurrenceScale m (z.2.2.2.2.value-z.2.2.2.1.value)
    |occurrenceEnergy (expandedWire z N)-s*weightedEnergy z| ≤ 5/8*(m:ℝ) := by
  sorry

end HYM072
