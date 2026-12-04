import Formal.PlacedEdgeRows
import Formal.Proof.RectangleWords
import Formal.Proof.GraphExport
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace HYM072.PortEdgeRows
open Encoding

theorem rows_for_assembled_port (s : PortSettings) (k : ℕ) :
    let e := 2^(k+7)
    let L := portLists s e
    let S := portGraphScale L (1/(2:ℚ)^k)
    listsGraph localCode (assemblePort s k).graph (rows L S) := by
  let L := portLists s (2^(k+7)); let S := portGraphScale L (1/(2:ℚ)^k)
  change listsGraph localCode (relabel (portLabels L S) (portWithEdges L S)) (rows L S)
  refine ⟨by rw [port_rows_length]; simp [relabel],?_⟩
  intro e; rw [rows_membership]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,Finset.mem_map.mpr ⟨q,hq,rfl⟩,(congrArg₂ Prod.mk (port_label_code L S q.1) (port_label_code L S q.2)).symm⟩
  · rintro ⟨p,mem,rfl⟩; obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp mem
    exact ⟨q,hq,congrArg₂ Prod.mk (port_label_code L S q.1) (port_label_code L S q.2)⟩

theorem listed_graph_nodup {V : Type} [DecidableEq V] (f : V ↪ ℕ) (G : OrderedGraph V) (es : List EdgeLabel)
    (spec : listsGraph f G es) : es.Nodup := by
  have eq : es.toFinset=G.edges.map (mapPair f) := by
    ext e; simp only [List.mem_toFinset,Finset.mem_map,spec.2]
    exact exists_congr fun q => and_congr_right fun _ => eq_comm
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(es:Multiset EdgeLabel))).mp
  change es.toFinset.card=es.length; rw [eq,Finset.card_map,spec.1]

private theorem place_code (lab : V ≃ Fin m) (u : V) (x : Unit ⊕ Fin n) :
    ((lab.sumCongr (Equiv.refl (Fin n))).trans finSumFinEquiv (portInclusion u n x)).val=locate (lab u).val m (localCode x) := by
  cases x with
  | inl => rfl
  | inr j => change m+j.val=locate _ m (1+j.val); simp [locate]

theorem attached_rows {V : Type} [Fintype V] [DecidableEq V] (lab : V ≃ Fin m) (D : OrderedGraph V) (u : V) (p : FixedPort)
    (old localEdges : List EdgeLabel) (before : listsGraph (fun i => (lab i).val) D old)
    (localSpec : listsGraph localCode p.graph localEdges) :
    let lab' := (lab.sumCongr (Equiv.refl (Fin p.fresh))).trans finSumFinEquiv
    listsGraph (fun i => (lab' i).val) (attachPort D u p) (old++placedAt (lab u).val m localEdges) := by
  let lab' := (lab.sumCongr (Equiv.refl (Fin p.fresh))).trans finSumFinEquiv
  have fresh (x : Unit ⊕ Fin p.fresh) : (lab' (portInclusion u _ x)).val=locate (lab u).val m (localCode x) := place_code lab u x
  refine ⟨by simp [placedAt,before.1,localSpec.1,(attached_port_counts D u p).1],?_⟩
  intro e; simp only [List.mem_append,placedAt,List.mem_map,before.2]
  constructor
  · rintro (⟨q,hq,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨_,Finset.mem_union_left _ (Finset.mem_map.mpr ⟨q,hq,rfl⟩),rfl⟩
    · obtain ⟨q,hq,rfl⟩ := (localSpec.2 _).mp hz
      refine ⟨_,Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q,hq,rfl⟩),?_⟩
      exact (congrArg₂ Prod.mk (fresh q.1) (fresh q.2)).symm
  · rintro ⟨q,hq,rfl⟩; rcases Finset.mem_union.mp hq with h|h <;> obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    · exact Or.inl ⟨z,hz,rfl⟩
    · refine Or.inr ⟨_,(localSpec.2 _).mpr ⟨z,hz,rfl⟩,?_⟩
      exact (congrArg₂ Prod.mk (fresh z.1) (fresh z.2)).symm

theorem batch_edge_rows {V : Type} [Fintype V] [DecidableEq V] (lab : V ≃ Fin m) (D : OrderedGraph V)
    (old : List EdgeLabel) (before : listsGraph (fun x => (lab x).val) D old)
    (ps : List (PortUse V)) (localRows : PortUse V → List EdgeLabel)
    (spec : ∀ p∈ps,listsGraph localCode p.port.graph (localRows p)) :
    let result := batchRows m (fun x => (lab x).val) old localRows ps
    let numbering := outputNumbering lab D ps
    result.1=numbering.1 ∧ (∀ x,(numbering.2 ((applyPorts D ps).work x)).val=(lab x).val) ∧
      listsGraph (fun i => (numbering.2 i).val) (applyPorts D ps).network.graph result.2 := by
  induction ps with
  | nil => exact ⟨rfl,fun _ => rfl,before⟩
  | cons p ps ih =>
    let out := applyPorts D ps
    let lab' := outputNumbering lab D ps
    let result := batchRows m (fun x => (lab x).val) old localRows ps
    obtain ⟨size,work,prev⟩ := ih (fun q h => spec _ (List.mem_cons_of_mem _ h))
    have add := attached_rows lab'.2 out.network.graph (out.work p.site) p.port result.2 (localRows p) prev (spec _ List.mem_cons_self)
    have center : (lab'.2 (out.work p.site)).val=(lab p.site).val := work _
    have eq := congrArg₂ (fun c n => placedAt c n (localRows p)) center (show lab'.1=result.1 from size.symm)
    rw [eq] at add
    exact ⟨congrArg (·+p.port.fresh) size,work,add⟩

end HYM072.PortEdgeRows
