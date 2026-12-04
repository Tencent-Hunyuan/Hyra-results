import Formal.Sectors
import Formal.Proof.GroundOrder
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem sector_decomposition (A : W → Matrix I I ℂ) :
    sectors A = ∑ x, diagonal (fun y : W => if x=y then (1:ℂ) else 0) ⊗ₖ A x := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x=y
  · subst y; simp [sectors,Matrix.sum_apply,kronecker_apply,ite_mul]
  · simp [sectors,Matrix.sum_apply,kronecker_apply,diagonal_apply,h]

theorem sector_positivity (A : W → Matrix I I ℂ) (h : ∀ i, (A i).PosSemidef) :
    (sectors A).PosSemidef := by
  rw [sector_decomposition]
  apply posSemidef_sum
  intro i _
  exact (PosSemidef.diagonal fun j => show 0 ≤ (if i=j then (1:ℂ) else 0) by split_ifs <;> simp).kronecker (h i)

theorem sector_ground [Nonempty W] [Nonempty I] (A : W → Matrix I I ℂ) (ha : ∀ i, (A i).IsHermitian) :
    matrixGround (sectors A) = Finset.univ.inf' Finset.univ_nonempty (fun i => matrixGround (A i)) := by
  let a := Finset.univ.inf' Finset.univ_nonempty (fun i => matrixGround (A i))
  have herm : (sectors A).IsHermitian := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases eq : x=y
    · subst y; simpa [conjTranspose_apply,sectors] using (ha x).apply i j
    · simp [conjTranspose_apply,sectors,eq,Ne.symm eq]
  apply le_antisymm
  · apply Finset.le_inf'
    intro x _
    let U : Matrix (W × I) I ℂ := fun p j => if p=(x,j) then 1 else 0
    have hu : Uᴴ*U=1 := by
      ext i j
      simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
      by_cases e : i=j <;> simp [U,one_apply,e,Prod.mk.injEq,ite_and,apply_ite,ite_mul,mul_ite] <;> tauto
    have compress : Uᴴ*sectors A*U=A x := by
      ext i j
      simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
      simp [U,apply_ite,Finset.sum_mul,ite_mul,mul_ite,Prod.mk.injEq,ite_and,sectors]
    exact compress ▸ compression_upper _ herm U hu
  · apply (ground_order_iff _ herm a).mpr
    have eq : sectors A - a • 1 = sectors (fun x => A x - a • 1) := by
      ext ⟨x,i⟩ ⟨y,j⟩
      by_cases e : x=y <;> by_cases f : i=j <;> simp [sectors,one_apply,e,f,Prod.mk.injEq]
    rw [eq]
    exact sector_positivity _ fun i => (ground_order_iff _ (ha i) a).mp (Finset.inf'_le _ (Finset.mem_univ _))
end HYM072
