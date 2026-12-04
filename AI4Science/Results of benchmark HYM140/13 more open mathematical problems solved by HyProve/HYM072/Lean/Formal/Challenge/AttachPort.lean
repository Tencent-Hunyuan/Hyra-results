import Formal.AttachPort

namespace HYM072
open Matrix
open scoped Kronecker
variable {W : Type} [DecidableEq W] [Fintype W]

theorem port_edges_disjoint (D : OrderedGraph W) (u : W) (G : FixedPort) :
    Disjoint (D.edges.map (mapPair (Function.Embedding.inl (β:=Fin G.fresh))))
      (G.graph.edges.map (mapPair (portInclusion u G.fresh))) := by
  sorry


theorem attached_port_counts (D : OrderedGraph W) (u : W) (G : FixedPort) :
    (attachPort D u G).edges.card=D.edges.card+G.graph.edges.card ∧
      Fintype.card (W ⊕ Fin G.fresh)=Fintype.card W+G.fresh := by
  sorry


theorem attached_graph_sum (D : OrderedGraph W) (u : W) (G : FixedPort) :
    graphOp fixedInteraction (attachPort D u G) =
    (∑ p ∈ D.edges, edgeOp fixedInteraction ((Sum.inl p.1,Sum.inl p.2) : (W ⊕ Fin G.fresh) × _)) +
      ∑ p ∈ G.graph.edges, edgeOp fixedInteraction (mapPair (portInclusion u G.fresh) p) := by
  sorry

end HYM072
