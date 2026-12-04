import Formal.PositiveTIM

namespace HYM072
open Encoding

theorem drop_zero_fields_matrix {n : ℕ} (p : PauliListing n) (O : Fin n→QMatrix n) :
    p.dropZeroFields.matrixWith O=p.matrixWith O := by
  sorry


theorem positive_TIM_pin {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b) (pos : p.nonnegative) :
    let z := positivePinOutput p a b
    let E := matrixGround (p.matrixWith negativeX)
    let beta := positivePinOffset p a b
    |weightedEnergy z-(E+beta)|≤(((b-a)/8:ℚ):ℝ) ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/4*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value ∧
    ((∀ u∈p.fields,u.1=0) → z=p.wire a b ∧ weightedEnergy z=E) := by
  sorry

end HYM072
