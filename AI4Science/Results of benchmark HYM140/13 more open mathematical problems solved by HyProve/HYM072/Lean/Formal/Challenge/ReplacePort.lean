import Formal.PlacedField

namespace HYM072
open Matrix
open scoped Kronecker
variable {W : Type} [Fintype W] [DecidableEq W]

theorem realize_on_work_graph (G : FixedPort) (u : W) (A : Matrix Bool Bool ℂ) (ha : A.IsHermitian)
    (ε : ℝ) (hG : G.Realizes A ε) (Y : Matrix (Spin W) (Spin W) ℂ) (hy : Y.IsHermitian) :
    |matrixGround (placedField u G+extendOld G.fresh Y)-
      ((G.offset:ℝ)+matrixGround (Y+atSite u A))| ≤ ε := by
  sorry


theorem replace_in_graph_energy (G : FixedPort) (D : OrderedGraph W) (u : W)
    (A : Matrix Bool Bool ℂ) (ha : A.IsHermitian) (ε : ℝ) (hG : G.Realizes A ε)
    (Y : Matrix (Spin W) (Spin W) ℂ) (hy : Y.IsHermitian) :
    |matrixGround (graphOp fixedInteraction (attachPort D u G)+extendOld G.fresh Y)-
      ((G.offset:ℝ)+matrixGround (graphOp fixedInteraction D+Y+atSite u A))| ≤ ε := by
  sorry

end HYM072
