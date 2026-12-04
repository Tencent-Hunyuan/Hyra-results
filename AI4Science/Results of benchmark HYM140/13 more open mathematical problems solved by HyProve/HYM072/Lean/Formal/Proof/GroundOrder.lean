import Formal.Tensor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Formal.Proof.ChainEnergy
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem ground_nonneg_iff (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    0 ≤ matrixGround A ↔ A.PosSemidef := by
  have h := matrixGround_isLeast A ha
  rw [ha.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro hg i
    exact hg.trans (h.2 (ha.eigenvalues_mem_spectrum_real i))
  · intro all
    obtain ⟨i,hi⟩ := ha.spectrum_real_eq_range_eigenvalues ▸ h.1
    exact (all i).trans_eq hi

theorem ground_order_iff (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (a : ℝ) :
    a ≤ matrixGround A ↔ (A-a • 1).PosSemidef := by
  rw [← ground_nonneg_iff _ (ha.sub (isHermitian_one.smul (show IsSelfAdjoint a from rfl))),
    matrixGround_sub_scalar _ ha,sub_nonneg]

theorem ground_monotone (A B : Matrix ι ι ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (order : (B-A).PosSemidef) : matrixGround A ≤ matrixGround B := by
  apply (ground_order_iff _ hb _).mpr
  have h := order.add ((ground_order_iff _ ha _).mp le_rfl)
  convert h using 1
  abel

theorem compression_upper (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (U : Matrix ι κ ℂ)
    (hu : Uᴴ*U=1) : matrixGround A ≤ matrixGround (Uᴴ*A*U) := by
  have hh : (Uᴴ*A*U).IsHermitian := by
    simp [IsHermitian,conjTranspose_mul,ha.eq,Matrix.mul_assoc]
  apply (ground_order_iff _ hh _).mpr
  have h := ((ground_order_iff _ ha _).mp le_rfl).conjTranspose_mul_mul_same U
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hu] using h

theorem compression_exact_with_penalty (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (U : Matrix ι κ ℂ) (hu : Uᴴ*U=1)
    (low : Uᴴ*A*U=B) (ε : ℝ) (order : (A-(matrixGround B-ε) • 1).PosSemidef) :
    matrixGround B-ε ≤ matrixGround A ∧ matrixGround A ≤ matrixGround B :=
  ⟨(ground_order_iff _ ha _).mpr order,low ▸ compression_upper A ha U hu⟩
end HYM072
