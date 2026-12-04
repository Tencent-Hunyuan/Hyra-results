import Formal.WireListing

namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows AssemblyInput
attribute [local irreducible] tilePort tileRows tileSetting

theorem legal_label_maps (z : OccWire) (legal : legalOcc z) :
    (linearLabels z.1 z.2.1).map Fin.val=z.2.1 ∧ (pairLabels z.1 z.2.2.1).map forgetPair=z.2.2.1 := by
  sorry


theorem wire_plan_and_seed (z : OccWire) (legal : legalOcc z) (K : ℕ) :
    let as := linearLabels z.1 z.2.1
    let es := pairLabels z.1 z.2.2.1
    let u := fun j => (es.get j).1
    let v := fun j => (es.get j).2
    (tilePlan K as.get u v).map (labelJob (fun i => (chainSiteLabels z.1 es.length i).val))=wireJobs z K ∧
      seedRows u v=wireSeeds z := by
  sorry


theorem listed_with_padding {V : Type} [DecidableEq V] {m : ℕ} (lab : V ≃ Fin m) (G : OrderedGraph V)
    (es : List EdgeLabel) (spec : listsGraph (fun i => (lab i).val) G es) (N : ℕ) :
    let L := (lab.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv
    listsGraph (fun i => (L i).val) (disjointGraph G (isolatedGraph N).graph) es := by
  sorry


theorem sorted_edge_listing {V : Type} [DecidableEq V] {m : ℕ} (lab : V ≃ Fin m) (D : OrderedGraph V)
    (es : List EdgeLabel) (spec : listsGraph (fun i => (lab i).val) D es) :
    es.Perm (sortedGraphEdges (relabel lab D)) := by
  sorry


theorem wire_listing_correct (z : OccWire) (legal : legalOcc z) :
    let K := countK z; let k := outerExp z
    initialBoundary z K k+N z=(simulateWire (N z) z).1 ∧
    (wireRowList z K k).Perm (simulateWire (N z) z).2.1 := by
  sorry

end HYM072.OccurrenceTiles
