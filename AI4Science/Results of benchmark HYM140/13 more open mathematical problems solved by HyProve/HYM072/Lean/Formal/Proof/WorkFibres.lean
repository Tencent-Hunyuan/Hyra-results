import Formal.WorkFibres
import Formal.Proof.ManyFibres
import Formal.Proof.Controlled
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped ComplexOrder Kronecker
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem work_fibres_hermitian (H : W → Matrix I I ℂ) (hh : ∀ s, (H s).IsHermitian) :
    (workFibres H).IsHermitian := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases he : s=t
  · subst t; simp [conjTranspose_apply,workFibres,(hh s).apply i j]
  · simp [conjTranspose_apply,workFibres,he,Ne.symm he]

theorem work_fibres_action (H : W → Matrix I I ℂ) (v : W × I → ℂ) (s : W) (i : I) :
    (workFibres H *ᵥ v) (s,i) = (H s *ᵥ (fun j => v (s,j))) i := by
  simp only [mulVec,dotProduct,workFibres,Fintype.sum_prod_type,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem work_fibres_pos (H : W → Matrix I I ℂ) (hh : ∀ s, (H s).PosSemidef) :
    (workFibres H).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨work_fibres_hermitian _ (fun s => (hh s).isHermitian),fun v => ?_⟩
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,work_fibres_action]
  exact Finset.sum_nonneg (fun s _ => (hh s).dotProduct_mulVec_nonneg (fun j => v (s,j)))

theorem work_projectors (v : W → I → ℝ) :
    workFibres (fun s => vectorProjector (fun j => (v s j:ℂ))) =
      fibreIsometry v*(fibreIsometry v)ᴴ := by
  ext ⟨s,i⟩ ⟨t,j⟩
  have conj (b : Prop) [Decidable b] (z : ℂ) : (starRingEnd ℂ) (if b then z else 0) = if b then (starRingEnd ℂ) z else 0 := by split_ifs <;> simp
  simp only [workFibres,Matrix.mul_apply,conjTranspose_apply,fibreIsometry,conj,
    vectorProjector,vecMulVec,Matrix.of_apply,Pi.star_apply,ite_mul,zero_mul]
  by_cases e : s=t <;> simp [e,Ne.symm]

theorem work_fibre_floor (H : W → Matrix I I ℂ) (v : W → I → ℝ) (a : W → ℝ) (L : ℝ)
    (h : ∀ s, (H s-a s • 1-L • (1-vectorProjector (fun j => (v s j:ℂ)))).PosSemidef) :
    (workFibres H-diagonal (fun s => (a s:ℂ)) ⊗ₖ (1 : Matrix I I ℂ)-
      L • (1-fibreIsometry v*(fibreIsometry v)ᴴ)).PosSemidef := by
  rw [← work_projectors]
  convert work_fibres_pos _ h using 1
  ext ⟨s,i⟩ ⟨t,j⟩
  simp only [workFibres,Matrix.sub_apply,Matrix.smul_apply,kronecker_apply,diagonal_apply,one_apply,
    Prod.mk.injEq,Complex.real_smul]
  by_cases e : s=t <;> by_cases f : i=j <;> simp [e,f]

theorem work_fibres_ground_columns (H : W → Matrix I I ℂ) (v : W → I → ℝ) (a : W → ℝ)
    (hv : ∀ s, H s *ᵥ (fun j => (v s j:ℂ)) = (a s:ℂ) • (fun j => (v s j:ℂ))) :
    workFibres H*fibreIsometry v=fibreIsometry v*diagonal (fun s => (a s:ℂ)) := by
  ext ⟨s,i⟩ t
  rw [mul_diagonal]
  change (workFibres H *ᵥ (fun j => fibreIsometry v j t)) (s,i)=_
  rw [work_fibres_action]
  by_cases eq : s=t
  · subst t; simp only [fibreIsometry,ite_true]; simpa [mul_comm] using congrFun (hv s) i
  · simp [fibreIsometry,eq,mulVec,dotProduct]
end HYM072
