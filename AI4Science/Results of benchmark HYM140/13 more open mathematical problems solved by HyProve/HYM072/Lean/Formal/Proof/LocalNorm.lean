import Formal.LocalNorm
import Formal.Proof.MatrixBlocks
import Formal.Proof.Pin
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {J I E : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype E] [DecidableEq E] [Nonempty E]

theorem norm_bound_of_gram (T : Matrix J J ℂ) (r : ℝ) (hr : 0≤r)
    (gram : ((r^2) • 1 - Tᴴ*T).PosSemidef) : ‖T‖ ≤ r := by
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap (Tᴴ*T) (sq_nonneg r) (posSemidef_conjTranspose_mul_self T).nonneg).mpr
    (show Tᴴ*T ≤ algebraMap ℝ _ (r^2) by rw [Algebra.algebraMap_eq_smul_one]; exact le_iff.mpr gram)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg T]

theorem lifted_gram_norm (A : Matrix I I ℂ) (e : J ≃ I × E) (r : ℝ) (hr : 0≤r)
    (h : ((r^2) • 1-Aᴴ*A).PosSemidef) :
    ‖(A ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e‖ ≤ r := by
  apply norm_bound_of_gram _ r hr
  have psd := (h.kronecker (PosSemidef.one (n:=E) (R:=ℂ))).submatrix e
  have eq : ((A ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e)ᴴ*((A ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e) =
      ((Aᴴ*A) ⊗ₖ (1 : Matrix E E ℂ)).submatrix e e := by
    simp [conjTranspose_submatrix,Matrix.submatrix_mul_equiv,conjTranspose_kronecker,← mul_kronecker_mul]
  rw [eq]
  convert psd using 1
  ext x y
  change (r^2:ℝ) • (1 : Matrix J J ℂ) x y - _ = _
  have idn : (1 : Matrix J J ℂ) x y = ((1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix E E ℂ)) (e x) (e y) := by
    rw [one_kronecker_one]; simp [one_apply,e.injective.eq_iff]
  rw [idn]
  cases hx : e x with | mk a b =>
    cases hy : e y with | mk c d =>
      simp [Matrix.submatrix_apply,hx,hy,kronecker_apply,Complex.real_smul,sub_mul,mul_assoc]

theorem fixed_interaction_gram : ((10:ℝ)^2 • (1 : Interaction)-fixedInteractionᴴ*fixedInteraction).PosSemidef := by
  let v : Bool × Bool → ℂ := fun z => if z.2 then 0 else 1
  let d : Bool × Bool → ℝ := fun z => match z with
    | (false,false) => 381/4
    | (false,true) => 99
    | (true,false) => 195/2
    | (true,true) => 0
  have pos : (diagonal (fun i => (d i:ℂ))).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ (d i:ℂ)
    have h : 0 ≤ d i := by rcases i with ⟨a,b⟩; cases a <;> cases b <;> norm_num [d]
    exact_mod_cast h
  have eq : (10:ℝ)^2 • (1 : Interaction)-fixedInteractionᴴ*fixedInteraction =
      diagonal (fun i => (d i:ℂ)) + (3/2:ℝ) • vecMulVec v (star v) := by
    ext ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [fixedInteraction,hStar,pairIndex,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
        d,v,one_apply,diagonal_apply,conjTranspose_apply,vecMulVec,Complex.real_smul]
  rw [eq]
  exact pos.add ((posSemidef_vecMulVec_self_star v).smul (show 0≤(3/2:ℝ) by norm_num))

theorem oriented_port_edge_bound (reverse : Bool) : ‖orientedPortEdge reverse E‖ ≤ 10 := by
  exact lifted_gram_norm _ _ _ (by norm_num) fixed_interaction_gram
end HYM072
