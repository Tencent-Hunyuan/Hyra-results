import Formal.MatrixBlocks
import Formal.Leakage
import Formal.Proof.MatrixBlocks
import Formal.Proof.ClampBasis
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]

theorem projected_clamp (H : Matrix I I ℂ) (hh : H.IsHermitian) (U : Matrix I J ℂ) (hu : Uᴴ*U=1)
    (Γ δ : ℝ) (hg : 0<Γ+δ) :
    let Q := 1-U*Uᴴ
    let A := Uᴴ*H*U
    let μ := matrixGround A
    let C := Q*H*U
    (Q*H*Q-(μ+Γ) • Q).PosSemidef →
    ((δ*(Γ+δ)) • 1-Cᴴ*C).PosSemidef →
    0≤μ-matrixGround H ∧ μ-matrixGround H≤δ := by
  let P := U*Uᴴ
  let Q := 1-P
  let A := Uᴴ*H*U
  let μ := matrixGround A
  let C := Q*H*U
  let T := fromCols U Q
  let D := Q*H*Q+(μ+Γ) • P
  dsimp only
  intro high cross
  have hp : Pᴴ=P := by simp [P,conjTranspose_mul]
  have hq : Qᴴ=Q := by simp [Q,conjTranspose_sub,hp]
  have pp : P*P=P := by simp [P,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu]
  have pq : P*Q=0 := by simp [Q,mul_sub,pp]
  have qp : Q*P=0 := by simp [Q,sub_mul,pp]
  have qq : Q*Q=Q := by calc
    Q*Q=(1-P)*Q := rfl
    _ = Q := by rw [sub_mul,one_mul,pq,sub_zero]
  have unit : T*Tᴴ=1 := by
    simp only [T,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows,hq,qq]
    change P+(1-P)=1; abel
  have ha : A.IsHermitian := by simp [A,IsHermitian,conjTranspose_mul,hh.eq,Matrix.mul_assoc]
  have hd : (D-(μ+Γ) • 1).PosSemidef := by
    convert high using 1
    change Q*H*Q+(μ+Γ) • P-(μ+Γ) • 1=Q*H*Q-(μ+Γ) • (1-P)
    rw [smul_sub]; abel
  let Z := fromBlocks (0 : Matrix J J ℂ) (0 : Matrix J I ℂ) (0 : Matrix I J ℂ) ((μ+Γ) • P)
  have blocks : fromBlocks A Cᴴ C D = Tᴴ*H*T+Z := by
    rw [show T=fromCols U Q from rfl,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul,
      fromRows_mul_fromCols,fromBlocks_add]
    simp [A,C,D,Z,conjTranspose_mul,hh.eq,hq,Matrix.mul_assoc]
  have van : T*Z*Tᴴ=0 := by
    simp [Z,T,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromBlocks,
      fromCols_mul_fromRows,Matrix.smul_mul,Matrix.mul_smul,qp]
  have lower := matrix_block_lower_of_leakage A C D μ Γ δ hg ((ground_order_iff A ha _).mp le_rfl) hd cross
  have take := lower.mul_mul_conjTranspose_same T
  have total : T*(fromBlocks A Cᴴ C D-(μ-δ) • 1)*Tᴴ = H-(μ-δ) • 1 := by
    rw [blocks,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,van,add_zero,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,unit]
    congr 1
    calc
      _ = (T*Tᴴ)*H*(T*Tᴴ) := by simp [Matrix.mul_assoc]
      _ = H := by rw [unit,one_mul,mul_one]
  rw [total] at take
  have lo := (ground_order_iff _ hh _).mpr take
  exact ⟨sub_nonneg.mpr (compression_upper H hh U hu),by linarith⟩
end HYM072
