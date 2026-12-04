import Formal.Antiferromagnetic

namespace HYM072
open Matrix
open scoped Kronecker

theorem pauli_listing_hermitian {n : ℕ} (p : PauliListing n) (O : Fin n→QMatrix n)
    (h : ∀ i,(O i).IsHermitian) : (p.matrixWith O).IsHermitian := by
  sorry


theorem positive_core_rows {n : ℕ} (p : PauliListing n) (x : Config n) :
    (∑ y, ‖(positiveCore p).matrixWith negativeX x y‖)≤(isingBudget p:ℝ) := by
  sorry


theorem signed_listing_decomposition {n : ℕ} (p : PauliListing n) (h : ∀ z∈p.fields,0≤z.1) :
    isingLogical ((positiveCore p).matrixWith negativeX) (fun i => (negativeWeight p i:ℝ))
      (fun i => (p.bonds.get i).2.first) (fun i => (p.bonds.get i).2.second) = p.matrixWith negativeX := by
  sorry


theorem antiferromagnetic_nonnegative {n : ℕ} (p : PauliListing n) (d : ℕ) (hd : 1≤d) :
    (antiferroListing p d).nonnegative := by
  sorry

end HYM072
