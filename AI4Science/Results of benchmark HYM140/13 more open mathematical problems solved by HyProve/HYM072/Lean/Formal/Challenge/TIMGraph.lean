import Formal.TIMGraph

namespace HYM072
open Encoding Polynomial

theorem linear_weight_to_graph (w : Bits) :
    ∃ y, graphField.decode (linearWeightToGraph w)=some y ∧ legalGraph y ∧ 1≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, weightedField.decode w=some z → WeightedPromise (fun N => N) (fun N => N) w.length z →
        (weightedEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤weightedEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  sorry


theorem general_TIM_to_unit_graph {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    ∃ y, graphField.decode (generalTIMToGraph J t g a b)=some y ∧ legalGraph y ∧
      1≤y.2.2.2.value-y.2.2.1.value ∧ (E≤a → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
      ((b:ℝ)≤E → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  sorry

end HYM072
