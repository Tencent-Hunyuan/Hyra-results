import Formal.PortCertificate
import Formal.PortBatch

namespace HYM072
open Encoding
variable {W : Type} [Fintype W] [DecidableEq W]

theorem batch_graph_resources (D : OrderedGraph W) (ps : List (PortUse W)) :
    let G := applyPorts D ps
    G.network.graph.edges.card=D.edges.card+(ps.map fun p => p.port.graph.edges.card).sum ∧
    Fintype.card G.network.Vertex=Fintype.card W+(ps.map fun p => p.port.fresh).sum ∧
    G.offset=(ps.map fun p => p.port.offset).sum := by
  sorry


theorem sum_fraction_encoding (qs : List ℚ) (r : ℕ) (size : ∀ q∈qs, ratHeight q≤2^r) :
    (fractionOf qs.sum).bits.length≤4*(r*qs.length+1)+3 := by
  sorry


theorem offset_height_from_bits (q : ℚ) : ratHeight q≤2^((fractionOf q).bits.length+1) := by
  sorry

end HYM072
