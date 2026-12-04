import Formal.SectorBlocks
import Formal.Proof.MatrixBlocks
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker
variable {W I : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype I] [DecidableEq I] [Nonempty I]

theorem split_matrix_blocks (i : I) (H : Matrix (W × I) (W × I) ℂ) (hh : H.IsHermitian) :
    H.submatrix (sectorCoords W i) (sectorCoords W i) = fromBlocks (sectorLow i H) (sectorLeak i H)ᴴ
      (sectorLeak i H) (sectorHigh i H) := by
  ext (x|x) (y|y) <;> first | rfl | exact (hh.apply _ _).symm

theorem sector_low_upper (i : I) (H : Matrix (W × I) (W × I) ℂ) (hh : H.IsHermitian) :
    matrixGround H ≤ matrixGround (sectorLow i H) := by
  let U : Matrix (W × I) W ℂ := fun z x => if z=(x,i) then 1 else 0
  have unit : Uᴴ*U=1 := by
    ext x y
    simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
    by_cases e : x=y <;> simp [U,Prod.mk.injEq,ite_and,apply_ite,ite_mul,mul_ite,one_apply,e,Ne.symm] <;> tauto
  have eq : Uᴴ*H*U=sectorLow i H := by
    ext x y
    simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
    simp [U,Prod.mk.injEq,ite_and,apply_ite,ite_mul,mul_ite,Finset.sum_mul,sectorLow]
  exact eq ▸ compression_upper _ hh U unit

theorem sector_block_energy (i : I) [Nonempty (Away i)] (H : Matrix (W × I) (W × I) ℂ) (hh : H.IsHermitian)
    (Γ δ : ℝ) (pos : 0<Γ+δ)
    (high : (sectorHigh i H - (matrixGround (sectorLow i H)+Γ) • 1).PosSemidef)
    (leak : ((δ*(Γ+δ)) • (1 : Matrix W W ℂ)-(sectorLeak i H)ᴴ*sectorLeak i H).PosSemidef) :
    matrixGround (sectorLow i H)-δ ≤ matrixGround H ∧ matrixGround H ≤ matrixGround (sectorLow i H) := by
  refine ⟨(ground_order_iff _ hh _).mpr ?_,sector_low_upper i H hh⟩
  let E := sectorCoords W i
  apply (posSemidef_submatrix_equiv E).mp
  simp only [Matrix.submatrix_sub,Matrix.submatrix_smul,Pi.sub_apply,Pi.smul_apply]
  have one : (1 : Matrix (W × I) (W × I) ℂ).submatrix E E = 1 := by ext x y; simp [one_apply,E.injective.eq_iff]
  rw [one,show H.submatrix E E = _ from split_matrix_blocks i H hh]
  exact matrix_block_lower_of_leakage _ _ _ _ _ _ pos
    ((ground_order_iff _ (hh.submatrix _) _).mp le_rfl) high leak

theorem sector_high_floor (i : I) (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix W W ℂ)
    (hy : Y.IsHermitian) (c γ : ℝ) (floor :
      (H - Y ⊗ₖ (1 : Matrix I I ℂ) - c • 1 - γ • ((1 : Matrix W W ℂ) ⊗ₖ pinOutside i)).PosSemidef) :
    (sectorHigh i H - (matrixGround Y+c+γ) • 1).PosSemidef := by
  let idx := fun x : W × Away i => (x.1,x.2.val)
  have f := floor.submatrix idx
  have lower := ((ground_order_iff _ hy _).mp le_rfl).kronecker (PosSemidef.one (n:=Away i) (R:=ℂ))
  convert f.add lower using 1
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.submatrix_apply,
    kronecker_apply,Matrix.one_apply,idx,sectorHigh,pinOutside,diagonal_apply,Complex.real_smul]
  by_cases e : x=y <;> by_cases v : a=b <;> simp [e,v,Prod.mk.injEq,Subtype.coe_inj,a.property,b.property] <;> ring
end HYM072
