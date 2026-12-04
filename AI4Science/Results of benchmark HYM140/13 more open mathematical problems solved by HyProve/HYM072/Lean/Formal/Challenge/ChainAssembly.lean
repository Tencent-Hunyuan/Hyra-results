import Formal.ChainAssembly

namespace HYM072
open Matrix WithLp
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {n m M : ℕ}

theorem assembly_low_space (L : ℝ) (hL : 100≤L) (u v : Fin M → Fin n) :
    ∃ ψ : Bool → Bool → Mediator,
    (∀ p r, ‖ψ p r‖=1 ∧ ‖ψ p r-basis00‖≤24/L) ∧
    let U := assemblyIsometry ψ u v
    let F := diagonal (fun x => (fibreEnergies L u v x:ℂ))
    let K := chainHamiltonian L u v
    Uᴴ*U=1 ∧ K.IsHermitian ∧ K*U=U*F ∧
      (K-F ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ)-L • (1-U*Uᴴ)).PosSemidef := by
  sorry


theorem assembly_diagonal_error (L : ℝ) (hL : 100≤L) (u v : Fin M → Fin n) :
    ‖diagonal (fun x => (fibreEnergies L u v x:ℂ)) -
      (((M:ℝ)*chi L) • (1 : QMatrix n)+alpha L • pairTerms u v)‖ ≤ 80000*M/L^4 := by
  sorry

end HYM072
