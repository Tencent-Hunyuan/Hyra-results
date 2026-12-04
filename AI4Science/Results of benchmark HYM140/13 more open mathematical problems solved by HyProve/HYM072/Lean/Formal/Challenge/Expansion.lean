import Formal.Expansion

namespace HYM072
open Encoding

theorem fractionOf_value (r : ℚ) : (fractionOf r).value = r := by
  sorry


theorem affine_threshold_value (s : ℕ) (q : Fraction) (m : ℤ) :
    (affineThreshold s q m).value = s*q.value+m := by
  sorry


theorem expanded_legal (z : WeightedWire) (N : ℕ) (rb rg : ℚ)
    (h : admissibleWeights z N rb rg = true) : legalOcc (expandedWire z N) := by
  sorry


theorem raw_expansion_legal (rb rg : ℕ → ℚ) (B : ℕ) (hB : 0 < B) (w : Bits) :
    ∃ z, occField.decode (rawExpansion rb rg B w) = some z ∧ legalOcc z := by
  sorry

end HYM072
