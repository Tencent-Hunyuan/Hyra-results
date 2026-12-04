import Formal.MatrixBlocks
import Formal.Leakage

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
  sorry

end HYM072
