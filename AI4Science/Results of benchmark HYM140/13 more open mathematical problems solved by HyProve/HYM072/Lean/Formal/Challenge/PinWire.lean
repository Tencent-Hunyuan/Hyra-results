import Formal.PinWire

namespace HYM072
open Matrix
open scoped Kronecker

theorem list_sum_indices {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α→β) :
    (xs.map f).sum=∑ i : Fin xs.length,f (xs.get i) := by
  sorry


theorem pin_listing_matrix {n : ℕ} (p : PauliListing n) (W : ℕ) :
    let m := p.fields.length
    splitMatrix n m ((pinListing p W).matrixWith localA)=
      transverseOutput p.diagonalPart (fun i => (p.fields.get i).2) (fun i => ((p.fields.get i).1:ℝ)) W := by
  sorry


theorem listing_diagonal_hermitian {n : ℕ} (p : PauliListing n) : p.diagonalPart.IsHermitian := by
  sorry


theorem positive_ising_to_weighted_wire {n : ℕ} (p : PauliListing n) (a b B : ℚ) (ab : a<b)
    (positive : p.nonnegative) (bound : ∀ i,5/4*(p.fields.get i).1≤B) :
    let m := p.fields.length
    let E := matrixGround (p.matrixWith (fun i => -pauliX i))
    let W := commonPinWeight m B ((b-a)/8)
    let β : ℚ := -(5/4*W*m)
    let y := pinWire p a b B
    |weightedEnergy y-(E+β)|≤(((b-a)/8:ℚ):ℝ) ∧
    (E≤a → weightedEnergy y≤y.2.2.2.1.value) ∧ ((b:ℝ)≤E → (y.2.2.2.2.value:ℝ)≤weightedEnergy y) ∧
    3/4*(b-a)≤y.2.2.2.2.value-y.2.2.2.1.value ∧
    (m=0 → weightedEnergy y=E ∧ y.2.2.2.1.value=a ∧ y.2.2.2.2.value=b) := by
  sorry

end HYM072
