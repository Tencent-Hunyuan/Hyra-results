import Formal.MatrixBlocks
import Formal.Leakage
import Formal.WorkFibres

namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {W I : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I] [DecidableEq I] [Nonempty I]

theorem whole_work_energy (K Y : Matrix (W × I) (W × I) ℂ) (hk : K.IsHermitian) (hy : Y.IsHermitian)
    (U : Matrix (W × I) W ℂ) (hu : Uᴴ*U=1) (F : Matrix W W ℂ) (diag : K*U=U*F)
    (w L b : ℝ) (hw : ‖Y‖≤w) (hb : 0≤b) (hL : 0<L) (sep : 2*w≤L/2)
    (floor : (K-F ⊗ₖ (1 : Matrix I I ℂ)-L • (1-U*Uᴴ)).PosSemidef)
    (leak : ‖(1-U*Uᴴ)*Y*U‖≤b) :
    let μ := matrixGround (F+Uᴴ*Y*U)
    0≤μ-matrixGround (K+Y) ∧ μ-matrixGround (K+Y)≤2*b^2/L := by
  sorry

end HYM072
