import Formal.IsingTransfer

namespace HYM072
open Matrix Encoding

theorem pauli_coefficient_bound {n : ℕ} (p : PauliListing n) :
    0 ≤ isingBudget p ∧ (∀ z∈p.fields, |z.1| ≤ isingBudget p) ∧ (∀ z∈p.bonds,|z.1| ≤ isingBudget p) := by
  sorry


theorem signed_to_weighted_transfer {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b)
    (fields : ∀ z∈p.fields,0≤z.1) :
    let z := signedToWeighted p a b
    let E := matrixGround (p.matrixWith negativeX)
    weightedField.decode (weightedField.write z)=some z ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value ∧
    (∀ q u,(q,u)∈z.2.1 → u<z.1 ∧ 0≤q.value) ∧
    ∀ q u v,(q,(u,v))∈z.2.2.1 → u<z.1 ∧ v<z.1 ∧ u≠v ∧ 0≤q.value := by
  sorry

end HYM072
