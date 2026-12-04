import Formal.ChainPlacement

namespace HYM072
open Matrix
variable {n M : ℕ}

theorem physical_graph_coordinates (u v : Fin M → Fin n) :
    (graphOp fixedInteraction (chainGraph u v)).submatrix (packedChains n M) (packedChains n M) =
      workFibres (fun s => fibreSum (fun j => physicalEdgeFibre (s (u j)) (s (v j)))) := by
  sorry

end HYM072
