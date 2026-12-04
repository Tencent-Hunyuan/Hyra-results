import Formal.BlockProduct
import Formal.Proof.IsingBlock
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace IsingBlock
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem tmul [Fintype V] (A : I → Matrix U V ℂ) (B : I → Matrix V W ℂ) :
    productMatrix A*productMatrix B=productMatrix (fun j => A j*B j) := by
  classical
  ext x y; simpa only [Matrix.mul_apply,productMatrix,Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun i v => A i (x i) v*B i v (y i))).symm
private theorem tadj (A : I → Matrix U V ℂ) : (productMatrix A)ᴴ=productMatrix (fun i => (A i)ᴴ) := by
  ext x y; simp [productMatrix,Matrix.conjTranspose_apply]
private theorem tone [DecidableEq U] : productMatrix (fun _ : I => (1 : Matrix U U ℂ))=1 := by
  classical
  ext x y
  by_cases h : x=y
  · subst y; simp [productMatrix]
  · obtain ⟨i,ne⟩ : ∃ i,x i≠y i := by by_contra! all; exact h (funext all)
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne ne)
private theorem zero_factor (A : I → Matrix U V ℂ) (i : I) (h : A i=0) : productMatrix A=0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun (congrFun h (x i)) (y i))

theorem encoded_blocks_isometry : (allCode I)ᴴ*allCode I=1 := by
  simp only [allCode,tadj,tmul,penalty_code_space.1,tone]

private theorem compressed_two (i j : I) (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    (allCode I)ᴴ*atSite i A*atSite j B*allCode I=
      productMatrix (fun k => codeᴴ*(if k=i then A else 1)*(if k=j then B else 1)*code) := by
  simp only [allCode,tadj,atSite,tmul]

theorem separate_field_terms (i j : I) (ne : i≠j) :
    (allCode I)ᴴ*atSite i field*atSite j field*allCode I=0 := by
  rw [compressed_two]; apply zero_factor _ i
  simp [ne,Matrix.mul_one,block_transverse_excitation.1]

private theorem penalty_field (i j : I) : atSite i pin*atSite j field*allCode I =
    if i=j then atSite j field*allCode I else 0 := by
  by_cases h : i=j
  · subst i; simp only [ite_true,atSite,allCode,tmul]; congr 1; funext k
    by_cases h : k=j <;> simp [h,block_transverse_excitation.2.1,Matrix.one_mul]
  · simp only [h,ite_false,atSite,allCode,tmul]
    apply zero_factor _ i
    simp [h,penalty_code_space.2.2.1,Matrix.mul_one]

theorem one_excitation_energy (μ : I → ℂ) : totalPin I*totalField μ*allCode I=totalField μ*allCode I := by
  simp only [totalPin,totalField,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl; intro j _
  simp [penalty_field]

private theorem same_field (i : I) :
    (allCode I)ᴴ*atSite i field*atSite i field*allCode I=atSite i ((2:ℂ) • (1-Z)) := by
  rw [compressed_two]; unfold atSite; congr 1; funext k
  by_cases h : k=i
  · simp only [h,ite_true]; rw [Matrix.mul_assoc _ field code,← block_transverse_excitation.2.1]
    simpa [Matrix.mul_assoc] using block_transverse_excitation.2.2
  · simp [h,Matrix.mul_one,penalty_code_space.1]

theorem global_second_order (μ : I → ℂ) :
    (allCode I)ᴴ*totalField μ*(totalPin I*totalField μ*allCode I) =
      ∑ i : I,(μ i)^2 • atSite i ((2:ℂ) • (1-Z)) := by
  rw [one_excitation_energy]
  simp only [totalField,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single i]
  · simp only [← Matrix.mul_assoc,smul_smul,same_field,pow_two]
  · intro j _ ne; simp only [← Matrix.mul_assoc,separate_field_terms _ _ ne,smul_zero]
  · simp

end IsingBlock
end HYM072
