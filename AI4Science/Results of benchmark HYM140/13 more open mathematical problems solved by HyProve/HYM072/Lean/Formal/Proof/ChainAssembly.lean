import Formal.ChainAssembly
import Formal.Proof.WholeClamp
import Formal.Proof.ChainEnergy
import Formal.Proof.FibreProduct
import Formal.Proof.Controlled
import Formal.Proof.Leakage
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {n m M : ℕ}

private theorem product_cast (v : Fin M → Mediator) :
    (fun j => ((ofLp (mediatorProduct v) j:ℝ):ℂ)) =
      chainVector (fun j => ofLp (complexVector (v j))) := by
  funext i; simp [chainVector,complexVector,mediatorProduct,Complex.ofReal_prod]

theorem assembly_low_space (L : ℝ) (hL : 100≤L) (u v : Fin M → Fin n) :
    ∃ ψ : Bool → Bool → Mediator,
    (∀ p r, ‖ψ p r‖=1 ∧ ‖ψ p r-basis00‖≤24/L) ∧
    let U := assemblyIsometry ψ u v
    let F := diagonal (fun x => (fibreEnergies L u v x:ℂ))
    let K := chainHamiltonian L u v
    Uᴴ*U=1 ∧ K.IsHermitian ∧ K*U=U*F ∧
      (K-F ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ)-L • (1-U*Uᴴ)).PosSemidef := by
  choose ψ unit pos eigen near using fibre_unit_vector L hL
  refine ⟨ψ,fun p r => ⟨unit p r,near p r⟩,?_,?_,?_,?_⟩
  · apply fibre_isometry_columns; intro x
    exact mediator_product_unit _ (fun j => unit _ _)
  · apply work_fibres_hermitian; intro x
    exact fibre_sum_hermitian _ (fun j => physical_fibre_hermitian L _ _)
  · apply work_fibres_ground_columns
    intro x
    rw [product_cast]
    have e := chain_vector_eigen (physicalFamily L u v x)
      (fun j => ofLp (complexVector (assemblyVectors ψ u v x j))) (fun j => (matrixGround (physicalFamily L u v x j):ℂ))
      (fun j => physical_real_ground L _ _ _ (eigen _ _))
    simpa [fibreEnergies,Complex.ofReal_sum] using e
  · apply work_fibre_floor
    intro x
    rw [product_cast]
    exact physical_many_fibre_order L hL (fun j => !(x (u j))) (fun j => !(x (v j)))
      (assemblyVectors ψ u v x) (fun j => unit _ _) (fun j => pos _ _) (fun j => eigen _ _)

theorem assembly_diagonal_error (L : ℝ) (hL : 100≤L) (u v : Fin M → Fin n) :
    ‖diagonal (fun x => (fibreEnergies L u v x:ℂ)) -
      (((M:ℝ)*chi L) • (1 : QMatrix n)+alpha L • pairTerms u v)‖ ≤ 80000*M/L^4 := by
  let f (j : Fin M) (x : Config n) := (matrixGround (physicalFamily L u v x j):ℂ)-
    ((chi L:ℂ)+(alpha L:ℂ)*zSign (u j) x*zSign (v j) x)
  have each (j : Fin M) (x : Config n) : ‖f j x‖≤80000/L^4 := by
    have size := effective_chain_norm L hL
    rw [effectiveChain,idealChain,diagonal_sub,l2_opNorm_diagonal] at size
    have b := (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤80000/L^4)).mp size (x (u j),x (v j))
    dsimp [f,physicalFamily,zSign]
    cases e : x (u j) <;> cases e' : x (v j) <;> simp [e,e',bitValue] at b ⊢ <;> convert b using 2 <;> push_cast <;> ring
  have eq : diagonal (fun x => (fibreEnergies L u v x:ℂ)) -
      (((M:ℝ)*chi L) • (1 : QMatrix n)+alpha L • pairTerms u v) =
      ∑ j, diagonal (f j) := by
    ext x y
    by_cases e : x=y
    · subst y
      simp [fibreEnergies,f,Matrix.sum_apply,diagonal_apply,one_apply,Complex.real_smul,pairTerms,localZZ,
        Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Complex.ofReal_sum,mul_assoc]
    · simp [e,diagonal_apply,one_apply,Matrix.sum_apply,pairTerms,localZZ]
  rw [eq]
  calc
    _ ≤ ∑ j : Fin M, ‖diagonal (f j)‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fin M, 80000/L^4 := Finset.sum_le_sum fun j _ => by
      rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (each j)
    _ = _ := by simp; ring
end HYM072
