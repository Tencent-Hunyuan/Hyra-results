import Formal.ExternalPin
import Formal.Proof.SectorBlocks
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {W I E : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem external_pin_low (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ) :
    sectorLow i (externalMix H Y) = (sectorLow i H) ⊗ₖ (1 : Matrix E E ℂ) + Y := by
  ext ⟨x,e⟩ ⟨y,f⟩
  simp [sectorLow,externalMix,extendPin,moveSpectator,kronecker_apply,one_apply]

theorem external_pin_floor (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ)
    (c γ : ℝ) (bound : (H-c • 1-γ • ((1 : Matrix W W ℂ) ⊗ₖ pinOutside i)).PosSemidef) :
    (externalMix H Y - Y ⊗ₖ (1 : Matrix I I ℂ) - c • 1 -
      γ • ((1 : Matrix (W × E) (W × E) ℂ) ⊗ₖ pinOutside i)).PosSemidef := by
  have pos := (bound.kronecker (PosSemidef.one (n:=E) (R:=ℂ))).submatrix (moveSpectator (W:=W) (I:=I) (E:=E))
  convert pos using 1
  ext ⟨⟨x,e⟩,j⟩ ⟨⟨y,f⟩,k⟩
  simp only [externalMix,add_sub_cancel_right,extendPin,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.submatrix_apply,moveSpectator,kronecker_apply,one_apply,Complex.real_smul,Prod.mk.injEq]
  by_cases ex : x=y <;> by_cases ef : e=f <;> by_cases jk : j=k <;> simp [ex,ef,jk]

theorem off_column_gram (i : I) (H : Matrix (W × I) (W × I) ℂ) :
    (sectorLeak i H)ᴴ * sectorLeak i H = (offColumn i H)ᴴ * offColumn i H := by
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro w _
  let val := fun j : I => (starRingEnd ℂ) (H (w,j) (x,i))*H (w,j) (y,i)
  change (∑ j : Away i, val j.val) = ∑ j : I, (starRingEnd ℂ) (if j=i then 0 else H (w,j) (x,i)) *
    (if j=i then 0 else H (w,j) (y,i))
  have split := Fintype.sum_subtype_add_sum_subtype (fun j : I => j≠i) (fun j => if j=i then 0 else val j)
  have yes (j : Away i) : (if j.val=i then 0 else val j.val) = val j.val := if_neg j.property
  have no (j : {j : I // ¬j≠i}) : (if j.val=i then 0 else val j.val) = 0 := if_pos (not_ne_iff.mp j.property)
  simp_rw [yes,no] at split
  simp only [Finset.sum_const_zero,add_zero] at split
  rw [split]
  apply Finset.sum_congr rfl; intro j _
  by_cases e : j=i <;> simp [e,val]

theorem external_leak_matrix (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ) :
    sectorLeak i (externalMix H Y) = ((sectorLeak i H) ⊗ₖ (1 : Matrix E E ℂ)).submatrix moveSpectator id := by
  ext ⟨⟨x,e⟩,j⟩ ⟨y,f⟩
  simp [sectorLeak,externalMix,extendPin,moveSpectator,kronecker_apply,one_apply,j.property]

theorem external_leak_budget (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ)
    (b : ℝ) (bound : (b • (1 : Matrix W W ℂ)-(offColumn i H)ᴴ*offColumn i H).PosSemidef) :
    (b • (1 : Matrix (W × E) (W × E) ℂ) -
      (sectorLeak i (externalMix H Y))ᴴ * sectorLeak i (externalMix H Y)).PosSemidef := by
  rw [← off_column_gram] at bound
  let T := (sectorLeak i H) ⊗ₖ (1 : Matrix E E ℂ)
  let perm : (((W × E) × Away i)) ≃ (W × Away i) × E :=
    ⟨moveSpectator,moveSpectator,by rintro ⟨⟨_,_⟩,_⟩; rfl,by rintro ⟨⟨_,_⟩,_⟩; rfl⟩
  have gram : (sectorLeak i (externalMix H Y))ᴴ * sectorLeak i (externalMix H Y) = Tᴴ*T := by
    rw [external_leak_matrix]
    ext x y
    exact perm.sum_comp (fun j => (starRingEnd ℂ) (T j x)*T j y)
  rw [gram]
  have prod : Tᴴ*T = ((sectorLeak i H)ᴴ*sectorLeak i H) ⊗ₖ (1 : Matrix E E ℂ) := by
    simp [T,conjTranspose_kronecker,← mul_kronecker_mul]
  rw [prod]
  convert bound.kronecker (PosSemidef.one (n:=E) (R:=ℂ)) using 1
  ext ⟨x,e⟩ ⟨y,f⟩
  simp only [Matrix.sub_apply,Matrix.smul_apply,kronecker_apply,one_apply,Prod.mk.injEq,Complex.real_smul]
  by_cases ex : x=y <;> by_cases ef : e=f <;> simp [ex,ef]
end HYM072
