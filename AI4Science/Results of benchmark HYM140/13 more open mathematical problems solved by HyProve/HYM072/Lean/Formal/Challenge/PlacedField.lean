import Formal.PlacedField

namespace HYM072
open Matrix
open scoped Kronecker
variable {W : Type} [Fintype W] [DecidableEq W]

theorem placed_graph_decomposition (D : OrderedGraph W) (u : W) (G : FixedPort) :
    graphOp fixedInteraction (attachPort D u G) =
      extendOld G.fresh (graphOp fixedInteraction D)+placedField u G := by
  sorry

end HYM072
