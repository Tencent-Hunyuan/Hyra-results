import Formal.Tensor

namespace HYM072
open Matrix
open scoped Kronecker
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem matrixGround_isLeast (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    IsLeast (spectrum ℝ A) (matrixGround A) := by
  sorry


theorem tensorSum_diagonalize (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∃ U : unitary (Matrix (ι × κ) (ι × κ) ℂ),
      tensorSum A B = Unitary.conjStarAlgAut ℂ _ U
        (diagonal fun p => ((ha.eigenvalues p.1 + hb.eigenvalues p.2 : ℝ) : ℂ)) := by
  sorry


theorem tensorSum_ground (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    matrixGround (tensorSum A B) = matrixGround A + matrixGround B := by
  sorry


theorem isolated_register (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    matrixGround (A ⊗ₖ (1 : Matrix κ κ ℂ)) = matrixGround A := by
  sorry

end HYM072
