import Formal.RectangleWords
import Formal.GraphExport
namespace HYM072.PortEdgeRows
open Encoding
def listsGraph {V : Type} [DecidableEq V] (code : V → ℕ) (G : OrderedGraph V) (es : List EdgeLabel) : Prop :=
  es.length=G.edges.card ∧ ∀ e,e∈es ↔ ∃ q∈G.edges,e=(code q.1,code q.2)
def placedAt (site base : ℕ) (es : List EdgeLabel) :=
  es.map (Prod.map (locate site base) (locate site base))
def batchRows {V : Type} (initial : ℕ) (work : V → ℕ) (old : List EdgeLabel)
    (localRows : PortUse V → List EdgeLabel) : List (PortUse V) → ℕ × List EdgeLabel
  | [] => (initial,old)
  | p::ps =>
    let prior := batchRows initial work old localRows ps
    (prior.1+p.port.fresh,prior.2++placedAt (work p.site) prior.1 (localRows p))
end HYM072.PortEdgeRows
