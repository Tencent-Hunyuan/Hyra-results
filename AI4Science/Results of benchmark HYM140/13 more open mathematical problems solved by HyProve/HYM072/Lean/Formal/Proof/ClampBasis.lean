import Formal.ClampBasis
import Formal.Proof.MatrixBlocks
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {J X : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype X] [DecidableEq X] [Nonempty X]

theorem isometry_matrix_norm (U : Matrix J X ℂ) (unit : Uᴴ*U=1) : ‖U‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [unit,norm_one] at h
  nlinarith [norm_nonneg U]

theorem compressed_matrix_norm (U V : Matrix J X ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (W : Matrix J J ℂ) : ‖Uᴴ*W*V‖ ≤ ‖W‖ := by
  have h := (Matrix.l2_opNorm_mul (Uᴴ*W) V).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Uᴴ W) (norm_nonneg _))
  simpa [Matrix.l2_opNorm_conjTranspose,isometry_matrix_norm U hu,isometry_matrix_norm V hv] using h

theorem ground_unitary_coordinates {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (U : Matrix J K ℂ) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (H : Matrix J J ℂ) (hh : H.IsHermitian) :
    matrixGround (Uᴴ*H*U)=matrixGround H := by
  have h' : (Uᴴ*H*U).IsHermitian := by simp [IsHermitian,conjTranspose_mul,hh.eq,Matrix.mul_assoc]
  refine le_antisymm ?_ (compression_upper _ hh _ hu)
  have lower := compression_upper _ h' Uᴴ (by simpa using hv)
  simpa only [conjTranspose_conjTranspose,← Matrix.mul_assoc,hv,Matrix.one_mul,
    Matrix.mul_assoc H U Uᴴ,Matrix.mul_one] using lower

theorem clamping_in_basis (U V : Matrix J X ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (orth : Uᴴ*V=0) (total : U*Uᴴ+V*Vᴴ=1) (W : Matrix J J ℂ) (hw : W.IsHermitian)
    (w e Γ : ℝ) (bounded : ‖W‖ ≤ w) (hg : 0<Γ) (sep : 4*w ≤ Γ) :
    ∀ (Y : Matrix X X ℂ), Y.IsHermitian →
      let H := pinBasisHamiltonian U V Y W e Γ
      let target := e+matrixGround (Y+Uᴴ*W*U)
      0 ≤ target-matrixGround H ∧ target-matrixGround H ≤ 2*w^2/Γ := by
  intro Y hy
  let A := Uᴴ*W*U
  let B := Uᴴ*W*V
  let D := Vᴴ*W*V
  let H := pinBasisHamiltonian U V Y W e Γ
  let F := fromCols U V
  have orthr : Vᴴ*U=0 := by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose orth
  have bound := fun (L R : Matrix J X ℂ) (hl : Lᴴ*L=1) (hr : Rᴴ*R=1) =>
    (compressed_matrix_norm _ _ hl hr W).trans bounded
  have herm (L : Matrix J X ℂ) : (Lᴴ*W*L).IsHermitian := by
    simp [IsHermitian,conjTranspose_mul,hw.eq,Matrix.mul_assoc]
  have hh : H.IsHermitian := by
    have diag (L : Matrix J X ℂ) (k : ℝ) : (L*(Y+k • 1)*Lᴴ).IsHermitian := by
      have hY := hy.add (isHermitian_one.smul (show IsSelfAdjoint k from rfl))
      simp [IsHermitian,conjTranspose_mul,hY.eq,Matrix.mul_assoc]
    exact ((diag U e).add (diag V (e+Γ))).add hw
  have fu : Fᴴ*F=1 := by
    simp only [F,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols,hu,hv,orth,orthr,fromBlocks_one]
  have fv : F*Fᴴ=1 := by
    simpa only [F,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows] using total
  have form (L R : Matrix J X ℂ) : Lᴴ*H*R =
      Lᴴ*U*(Y+e • 1)*(Uᴴ*R)+Lᴴ*V*(Y+(e+Γ) • 1)*(Vᴴ*R)+Lᴴ*W*R := by
    simp only [H,pinBasisHamiltonian,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  have eq : Fᴴ*H*F = clampedBlocks Γ Y A B D+e • 1 := by
    unfold F
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul,fromRows_mul_fromCols]
    simp only [form,hu,hv,orth,orthr,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
    have adj : Bᴴ=Vᴴ*W*U := by simp [B,conjTranspose_mul,hw.eq,Matrix.mul_assoc]
    rw [clampedBlocks,adj,← fromBlocks_one (l:=X) (m:=X),fromBlocks_smul,fromBlocks_add]
    simp only [smul_zero,add_zero,add_smul,A,D,B]
    congr 1 <;> abel
  have est := uniform_two_level_clamp A B D (herm U) (herm V) w Γ ((norm_nonneg _).trans bounded)
    hg sep (bound U U hu hu) (bound U V hu hv) (bound V V hv hv) Y hy
  have hc : (clampedBlocks Γ Y A B D).IsHermitian :=
    IsHermitian.fromBlocks (hy.add (herm U)) rfl ((hy.add (herm V)).add (isHermitian_one.smul (show IsSelfAdjoint Γ from rfl)))
  have value := ground_unitary_coordinates F fu fv H hh
  rw [eq,← sub_neg_eq_add,← neg_smul,matrixGround_sub_scalar _ hc] at value
  dsimp only
  change 0 ≤ e+matrixGround (Y+A)-matrixGround H ∧ e+matrixGround (Y+A)-matrixGround H ≤ _
  constructor <;> linarith only [value,est.1,est.2]
end HYM072
