import Formal.PlacedEdgeRows

namespace HYM072.PortEdgeRows
open Encoding

theorem rows_for_assembled_port (s : PortSettings) (k : ℕ) :
    let e := 2^(k+7)
    let L := portLists s e
    let S := portGraphScale L (1/(2:ℚ)^k)
    listsGraph localCode (assemblePort s k).graph (rows L S) := by
  sorry


theorem listed_graph_nodup {V : Type} [DecidableEq V] (f : V ↪ ℕ) (G : OrderedGraph V) (es : List EdgeLabel)
    (spec : listsGraph f G es) : es.Nodup := by
  sorry


theorem attached_rows {V : Type} [Fintype V] [DecidableEq V] (lab : V ≃ Fin m) (D : OrderedGraph V) (u : V) (p : FixedPort)
    (old localEdges : List EdgeLabel) (before : listsGraph (fun i => (lab i).val) D old)
    (localSpec : listsGraph localCode p.graph localEdges) :
    let lab' := (lab.sumCongr (Equiv.refl (Fin p.fresh))).trans finSumFinEquiv
    listsGraph (fun i => (lab' i).val) (attachPort D u p) (old++placedAt (lab u).val m localEdges) := by
  sorry


theorem batch_edge_rows {V : Type} [Fintype V] [DecidableEq V] (lab : V ≃ Fin m) (D : OrderedGraph V)
    (old : List EdgeLabel) (before : listsGraph (fun x => (lab x).val) D old)
    (ps : List (PortUse V)) (localRows : PortUse V → List EdgeLabel)
    (spec : ∀ p∈ps,listsGraph localCode p.port.graph (localRows p)) :
    let result := batchRows m (fun x => (lab x).val) old localRows ps
    let numbering := outputNumbering lab D ps
    result.1=numbering.1 ∧ (∀ x,(numbering.2 ((applyPorts D ps).work x)).val=(lab x).val) ∧
      listsGraph (fun i => (numbering.2 i).val) (applyPorts D ps).network.graph result.2 := by
  sorry

end HYM072.PortEdgeRows
