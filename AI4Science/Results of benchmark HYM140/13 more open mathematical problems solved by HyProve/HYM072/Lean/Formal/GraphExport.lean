import Formal.PortCertificate
import Formal.PortBatch
import Formal.OccurrenceGraph
import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
import Formal.GraphLabels
namespace HYM072
open Encoding
/-- Integer labels follow the allocation order, starting with the input vertices. -/
def outputNumbering {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (lab : W ≃ Fin n) (D : OrderedGraph W) :
    (ps : List (PortUse W)) → Σ k, (applyPorts D ps).network.Vertex ≃ Fin k
  | [] => ⟨n,lab⟩
  | p::tail =>
    let prev := outputNumbering lab D tail
    ⟨prev.1+p.port.fresh, (prev.2.sumCongr (Equiv.refl _)).trans finSumFinEquiv⟩

def sortedGraphEdges {k : ℕ} (G : OrderedGraph (Fin k)) : List EdgeLabel :=
  ((G.edges.map finProdFinEquiv.toEmbedding).sort).map fun i =>
    let q : Fin k × Fin k := finProdFinEquiv.symm i
    (q.1.val,q.2.val)

def exportGraph {V : Type} {n : ℕ} (lab : V ≃ Fin n) (G : OrderedGraph V) (a b : ℚ) : GraphWire :=
  (n,sortedGraphEdges (relabel lab G),fractionOf a,fractionOf b)
end HYM072
