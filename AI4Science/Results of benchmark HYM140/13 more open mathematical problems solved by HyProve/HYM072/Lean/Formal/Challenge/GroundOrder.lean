import Formal.Tensor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

namespace HYM072
open Matrix
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem ground_nonneg_iff (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    0 ≤ matrixGround A ↔ A.PosSemidef := by
  sorry


theorem ground_order_iff (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (a : ℝ) :
    a ≤ matrixGround A ↔ (A-a • 1).PosSemidef := by
  sorry


theorem ground_monotone (A B : Matrix ι ι ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (order : (B-A).PosSemidef) : matrixGround A ≤ matrixGround B := by
  sorry


theorem compression_upper (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (U : Matrix ι κ ℂ)
    (hu : Uᴴ*U=1) : matrixGround A ≤ matrixGround (Uᴴ*A*U) := by
  sorry


theorem compression_exact_with_penalty (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (U : Matrix ι κ ℂ) (hu : Uᴴ*U=1)
    (low : Uᴴ*A*U=B) (ε : ℝ) (order : (A-(matrixGround B-ε) • 1).PosSemidef) :
    matrixGround B-ε ≤ matrixGround A ∧ matrixGround A ≤ matrixGround B := by
  sorry

end HYM072
