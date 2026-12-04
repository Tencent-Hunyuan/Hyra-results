import Formal.TIMInput

namespace HYM072
open Encoding

theorem dense_TIM_codec : timField.Lawful ∧ timField.Exact := by
  sorry


theorem dense_TIM_raw_reduction (bound : ℕ→ℕ) (w : Bits) :
    ∃ y, graphField.decode (rawTIMToUnit bound w)=some y ∧ legalGraph y ∧ 1≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, timField.decode w=some z → z.admissible (bound w.length)=true →
        (z.energy≤z.lower → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.upper:ℝ)≤z.energy → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  sorry

end HYM072
