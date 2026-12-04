import Formal.MatrixBlocks
import Formal.Leakage
import Formal.WorkFibres
import Formal.Proof.ProjectedClamp
import Formal.Proof.WorkFibres
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {W I : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I] [DecidableEq I] [Nonempty I]

private theorem norm_ceiling {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix J J ℂ)
    (hh : B.IsHermitian) (w : ℝ) (bound : ‖B‖≤w) : (w • 1-B).PosSemidef := by
  apply le_iff.mp
  apply (IsSelfAdjoint.le_algebraMap_norm_self B hh.isSelfAdjoint).trans
  rw [Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right bound zero_le_one

theorem whole_work_energy (K Y : Matrix (W × I) (W × I) ℂ) (hk : K.IsHermitian) (hy : Y.IsHermitian)
    (U : Matrix (W × I) W ℂ) (hu : Uᴴ*U=1) (F : Matrix W W ℂ) (diag : K*U=U*F)
    (w L b : ℝ) (hw : ‖Y‖≤w) (hb : 0≤b) (hL : 0<L) (sep : 2*w≤L/2)
    (floor : (K-F ⊗ₖ (1 : Matrix I I ℂ)-L • (1-U*Uᴴ)).PosSemidef)
    (leak : ‖(1-U*Uᴴ)*Y*U‖≤b) :
    let μ := matrixGround (F+Uᴴ*Y*U)
    0≤μ-matrixGround (K+Y) ∧ μ-matrixGround (K+Y)≤2*b^2/L := by
  let H := K+Y
  let Q := 1-U*Uᴴ
  let A := F+Uᴴ*Y*U
  let μ := matrixGround A
  let Γ := L/2
  let δ := 2*b^2/L
  have hH : H.IsHermitian := hk.add hy
  have hq : Qᴴ=Q := by simp [Q,conjTranspose_sub,conjTranspose_mul]
  have qu : Q*U=0 := by simp [Q,Matrix.sub_mul,Matrix.mul_assoc,hu]
  have qq : Q*Q=Q := by
    calc Q*Q = Q*(1-U*Uᴴ) := rfl
         _ = _ := by rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,qu,Matrix.zero_mul,sub_zero]
  have low : Uᴴ*H*U=A := by simp [H,A,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,diag,← Matrix.mul_assoc Uᴴ U,hu]
  have hA : A.IsHermitian := low ▸ (show (Uᴴ*H*U).IsHermitian by simp [IsHermitian,conjTranspose_mul,hH.eq,Matrix.mul_assoc])
  have up := (norm_ceiling Y hy w hw).conjTranspose_mul_mul_same U
  have down := norm_ceiling (-Y) hy.neg w (by simpa using hw)
  have bound : (F-(μ-w) • 1).PosSemidef := by
    have f := ((ground_order_iff A hA μ).mp le_rfl).add up
    convert f using 1
    simp [A,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_smul,hu,Matrix.mul_assoc]
    abel
  have full : (H-(μ-2*w) • 1-L • Q).PosSemidef := by
    have lifted := bound.kronecker (PosSemidef.one (n:=I) (R:=ℂ))
    have f := (floor.add lifted).add down
    convert f using 1
    have dist : (F-(μ-w) • 1) ⊗ₖ (1 : Matrix I I ℂ)=F ⊗ₖ 1-(μ-w) • 1 := by
      ext ⟨x,i⟩ ⟨y,j⟩
      simp only [Matrix.sub_apply,Matrix.smul_apply,kronecker_apply,one_apply,Prod.mk.injEq,Complex.real_smul]
      by_cases a : x=y <;> by_cases c : i=j <;> simp [a,c] <;> ring
    rw [dist]; simp only [H,Q,sub_neg_eq_add,sub_smul,two_mul,add_smul]; abel
  have high : (Q*H*Q-(μ+Γ) • Q).PosSemidef := by
    have f := full.conjTranspose_mul_mul_same Q
    have qp : Q.PosSemidef := by simpa [hq,qq] using posSemidef_conjTranspose_mul_self Q
    have slack := qp.smul (show 0≤L-2*w-Γ by dsimp [Γ]; linarith)
    convert f.add slack using 1
    simp only [hq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,qq,sub_smul,add_smul]
    abel
  have same : Q*H*U=Q*Y*U := by
    simp [H,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,diag,← Matrix.mul_assoc Q U,qu]
  have cross : ((δ*(Γ+δ)) • 1-(Q*H*U)ᴴ*(Q*H*U)).PosSemidef := by
    rw [same]
    let J := Q*Y*U
    have jj := posSemidef_conjTranspose_mul_self J
    have n : ‖Jᴴ*J‖ ≤ δ*(Γ+δ) := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]
      have small := pow_le_pow_left₀ (norm_nonneg J) leak 2
      have enough : b^2=δ*Γ := by dsimp [δ,Γ]; field_simp <;> ring
      nlinarith only [small,enough,sq_nonneg δ]
    exact norm_ceiling _ jj.isHermitian _ n
  have positive : 0<Γ+δ := by dsimp [Γ,δ]; positivity
  have result := projected_clamp H hH U hu Γ δ positive
  dsimp only at result
  rw [low] at result
  exact result high cross
end HYM072
