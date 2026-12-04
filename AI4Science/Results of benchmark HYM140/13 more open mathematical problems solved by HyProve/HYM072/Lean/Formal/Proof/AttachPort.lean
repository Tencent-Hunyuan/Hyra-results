import Formal.AttachPort
import Formal.Proof.PortTheorem
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {W : Type} [DecidableEq W] [Fintype W]

theorem port_edges_disjoint (D : OrderedGraph W) (u : W) (G : FixedPort) :
    Disjoint (D.edges.map (mapPair (Function.Embedding.inl (β:=Fin G.fresh))))
      (G.graph.edges.map (mapPair (portInclusion u G.fresh))) := by
  apply Finset.disjoint_left.mpr
  intro edge old new
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp new
  obtain ⟨⟨x,y⟩,_,eq⟩ := Finset.mem_map.mp old
  rcases q with ⟨i,j⟩
  cases i with
  | inr i => cases congrArg Prod.fst eq
  | inl i =>
    cases j with
    | inr j => cases congrArg Prod.snd eq
    | inl j => exact G.graph.loopFree _ hq (congrArg Sum.inl (Subsingleton.elim i j))

theorem attached_port_counts (D : OrderedGraph W) (u : W) (G : FixedPort) :
    (attachPort D u G).edges.card=D.edges.card+G.graph.edges.card ∧
      Fintype.card (W ⊕ Fin G.fresh)=Fintype.card W+G.fresh := by
  simp [attachPort,Finset.card_union_of_disjoint (port_edges_disjoint D u G)]

theorem attached_graph_sum (D : OrderedGraph W) (u : W) (G : FixedPort) :
    graphOp fixedInteraction (attachPort D u G) =
    (∑ p ∈ D.edges, edgeOp fixedInteraction ((Sum.inl p.1,Sum.inl p.2) : (W ⊕ Fin G.fresh) × _)) +
      ∑ p ∈ G.graph.edges, edgeOp fixedInteraction (mapPair (portInclusion u G.fresh) p) := by
  unfold graphOp
  dsimp only [attachPort]
  rw [Finset.sum_union (port_edges_disjoint D u G)]
  simp [Finset.sum_map,mapPair]; rfl

end HYM072
