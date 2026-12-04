import Formal.Spectator

namespace HYM072
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem atSite_tensor (u : V) (A : Matrix Bool Bool ℂ) :
    atSite u A = (A ⊗ₖ (1 : Matrix (Spin (spectators u)) (Spin (spectators u)) ℂ)).submatrix
      (splitAt u) (splitAt u) := by
  sorry


theorem atSite_positive (u : V) (A : Matrix Bool Bool ℂ) (ha : A.PosSemidef) :
    (atSite u A).PosSemidef := by
  sorry


theorem single_site_one (u : V) : atSite u (1 : Matrix Bool Bool ℂ) = 1 := by
  sorry


theorem atSite_x {n : ℕ} (u : Fin n) (A : Matrix Bool Bool ℂ)
    (diag : ∀ b, A b b=0) (flip : ∀ b, A b (!b)=1) :
    atSite u A = pauliX u := by
  sorry


theorem atSite_diagonal (u : V) (f : Bool → ℂ) :
    atSite u (diagonal f) = diagonal (fun x => f (x u)) := by
  sorry

end HYM072
