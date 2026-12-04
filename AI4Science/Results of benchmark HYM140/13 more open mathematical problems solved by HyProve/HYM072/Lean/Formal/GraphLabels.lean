import Formal.GraphWire
import Formal.Graph
namespace HYM072
open Encoding
/-- Labels are interpreted on the unary register specified in the bit string. -/
def graphOn (n : ℕ) (es : List EdgeLabel) : OrderedGraph (Fin n) where
  edges := Finset.univ.filter fun e => e.1 ≠ e.2 ∧ (e.1.val,e.2.val) ∈ es
  loopFree := by intro e he; exact (Finset.mem_filter.mp he).2.1

def relabel {V W : Type*} (e : V ≃ W) (G : OrderedGraph V) : OrderedGraph W where
  edges := G.edges.map (mapPair e.toEmbedding)
  loopFree := by
    intro edge h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
    exact fun eq => G.loopFree p hp (e.injective eq)

noncomputable def wireGraphEnergy (h : Interaction) (z : GraphWire) :=
  matrixGround (graphOp h (graphOn z.1 z.2.1))

end HYM072
