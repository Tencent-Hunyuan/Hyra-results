import Formal.TIMPromise

namespace HYM072
open Encoding Matrix Polynomial
open scoped Kronecker

theorem weighted_padding_ground {n : ℕ} (p : PauliListing n) (a b : ℚ) (k : ℕ) :
    weightedEnergy ((p.pad k).wire a b)=weightedEnergy (p.wire a b) := by
  sorry


theorem bounded_weight_promise {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b) (pos : p.nonnegative) :
    let z := boundedWeightWire p a b
    WeightedPromise (fun N => N) (fun N => N) (weightedField.write z).length z := by
  sorry


theorem bounded_TIM_source {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let z := boundedTIMWire J t g a b
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    WeightedPromise (fun N => N) (fun N => N) (weightedField.write z).length z ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value := by
  sorry

end HYM072
