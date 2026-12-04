import Formal.WorkFields
import Formal.Proof.ChainAssembly
import Formal.Proof.LocalNorm
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {n m M : ℕ}

theorem lifted_work_bound (w : Fin m → Fin n) (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ‖workLift (Config n) I (workTerms w)‖≤5/4*(m:ℝ) := by
  have single (u : Fin n) : ‖workLift (Config n) I (localA u)‖≤5/4 := by
    have gram : (((5/4:ℝ)^2) • (1 : QMatrix n)-(localA u)ᴴ*localA u).PosSemidef := by
      rw [(a_hermitian u).eq,a_square]
      have eq : ((5/4:ℝ)^2) • (1 : QMatrix n)=(25/16:ℂ) • 1 := by
        ext x y; simp [Complex.real_smul]; norm_num
      rw [eq,sub_self]; exact PosSemidef.zero
    exact lifted_gram_norm (E:=I) _ (Equiv.refl _) _ (by norm_num) gram
  rw [workTerms,map_sum]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j _ => single (w j))).trans_eq (by simp; ring))

private theorem diag_comm {W I : Type*} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    (v : W → I → ℝ) (f : W → ℂ) :
    workLift W I (diagonal f)*fibreIsometry v=fibreIsometry v*diagonal f := by
  ext ⟨x,i⟩ y
  rw [mul_diagonal]
  simp only [workLift,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,one_apply,diagonal_apply,fibreIsometry]
  by_cases eq : x=y <;> simp [eq,ite_mul,mul_ite,mul_comm,Ne.symm]

theorem work_field_errors (w : Fin m → Fin n) (u v : Fin M → Fin n) (ψ : Bool → Bool → Mediator)
    (L : ℝ) (hL : 100≤L) (unit : ∀ p r, ‖ψ p r‖=1) (near : ∀ p r, ‖ψ p r-basis00‖≤24/L) :
    let U := assemblyIsometry ψ u v
    let T := workLift (Config n) (ChainConfig M)
    ‖workCompression U (T (workTerms w))-workTerms w‖ ≤ 1152*m*M/L^2 ∧
      ‖workLeak U (T (workTerms w))‖ ≤ 48*m*M/L := by
  let U := assemblyIsometry ψ u v
  let T := workLift (Config n) (ChainConfig M)
  let D := workCompression U ∘ₗ T - LinearMap.id
  let J := workLeak U ∘ₗ T
  let vec := assemblyVectors ψ u v
  have units (x : Config n) (j : Fin M) : ‖vec x j‖=1 := unit _ _
  have nears (x : Config n) (j : Fin M) : ‖vec x j-basis00‖≤24/L := near _ _
  have same (c : Fin n) (x : Config n) (j : Fin M) (h : j ∉ (Finset.univ : Finset (Fin M))) : vec x j=vec (flipBit c x) j :=
    False.elim (h (Finset.mem_univ _))
  have hu : Uᴴ*U=1 := fibre_isometry_columns _ (fun x => mediator_product_unit _ (units x))
  have zeroD (c : Fin n) : D (pauliZ c)=0 := by
    change Uᴴ*(T (pauliZ c))*U-pauliZ c=0
    rw [Matrix.mul_assoc,show T (pauliZ c)*U=U*pauliZ c from diag_comm _ _,← Matrix.mul_assoc,hu,Matrix.one_mul,sub_self]
  have zeroJ (c : Fin n) : J (pauliZ c)=0 := by
    change (1-U*Uᴴ)*T (pauliZ c)*U=0
    rw [Matrix.mul_assoc,show T (pauliZ c)*U=U*pauliZ c from diag_comm _ _,← Matrix.mul_assoc]
    simp [Matrix.sub_mul,Matrix.mul_assoc,hu]
  have errD (c : Fin n) : ‖D (localA c)‖≤1152*M/L^2 := by
    rw [localA,map_add,map_neg,map_smul,zeroD,smul_zero,add_zero,norm_neg]
    change ‖Uᴴ*(pauliX c ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ))*U-pauliX c‖≤_
    simpa only [U,assemblyIsometry,vec,ChainConfig,Finset.card_univ,Fintype.card_fin] using compressed_flip_difference c vec L hL Finset.univ units nears (same c)
  have errJ (c : Fin n) : ‖J (localA c)‖≤48*M/L := by
    rw [localA,map_add,map_neg,map_smul,zeroJ,smul_zero,add_zero,norm_neg]
    change ‖outsideStep U (pauliX c ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ))‖≤_
    simpa only [U,assemblyIsometry,vec,ChainConfig,Finset.card_univ,Fintype.card_fin] using compressed_flip_leakage c vec L hL Finset.univ units nears (same c)
  change ‖D (workTerms w)‖≤_ ∧ ‖J (workTerms w)‖≤_
  rw [workTerms,map_sum,map_sum]
  constructor
  · exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => errD (w i))).trans_eq (by simp; ring))
  · exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => errJ (w i))).trans_eq (by simp; ring))
end HYM072
