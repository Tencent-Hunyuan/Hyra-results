import Formal.WireListing
import Formal.Proof.TileSchedule
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows AssemblyInput
attribute [local irreducible] tilePort tileRows tileSetting

theorem legal_label_maps (z : OccWire) (legal : legalOcc z) :
    (linearLabels z.1 z.2.1).map Fin.val=z.2.1 ∧ (pairLabels z.1 z.2.2.1).map forgetPair=z.2.2.1 := by
  obtain ⟨n,xs,es,a,b⟩ := z
  obtain ⟨lx,le,gap⟩ := legal
  constructor
  · change (linearLabels n xs).map Fin.val=xs
    change ∀ i∈xs,i<n at lx
    clear le gap; induction xs with
    | nil => rfl
    | cons u us ih =>
      have h := lx u List.mem_cons_self
      have tail := ih (fun i hi => lx i (List.mem_cons_of_mem _ hi))
      simpa only [linearLabels,List.filterMap_cons,dif_pos h,List.map_cons] using congrArg (List.cons u) tail
  · change (pairLabels n es).map forgetPair=es
    change ∀ e∈es,e.1<n ∧ e.2<n ∧ e.1≠e.2 at le
    clear lx gap; induction es with
    | nil => rfl
    | cons p ps ih =>
      have h := le p List.mem_cons_self
      have tail := ih (fun e he => le e (List.mem_cons_of_mem _ he))
      simpa only [pairLabels,List.filterMap_cons,dif_pos h,List.map_cons,forgetPair] using congrArg (List.cons p) tail

private theorem flat_indices (xs : List A) (f : ℕ → A → List B) :
    (List.finRange xs.length).flatMap (fun i => f i.val (xs.get i))=xs.zipIdx.flatMap (fun q => f q.2 q.1) := by
  have eq : (List.finRange xs.length).map (fun i => (xs.get i,i.val))=xs.zipIdx := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp [List.getElem_zipIdx,List.getElem_finRange]
  rw [←eq,List.flatMap_map]

theorem wire_plan_and_seed (z : OccWire) (legal : legalOcc z) (K : ℕ) :
    let as := linearLabels z.1 z.2.1
    let es := pairLabels z.1 z.2.2.1
    let u := fun j => (es.get j).1
    let v := fun j => (es.get j).2
    (tilePlan K as.get u v).map (labelJob (fun i => (chainSiteLabels z.1 es.length i).val))=wireJobs z K ∧
      seedRows u v=wireSeeds z := by
  let as := linearLabels z.1 z.2.1; let es := pairLabels z.1 z.2.2.1
  let code := fun i => (chainSiteLabels z.1 es.length i).val
  have hx : as.map Fin.val=z.2.1 := (legal_label_maps z legal).1
  have he : es.map forgetPair=z.2.2.1 := (legal_label_maps z legal).2
  have u_eq (j : Fin es.length) : (chainPlan K (fun i => (es.get i).1) (fun i => (es.get i).2) j).map (labelJob code)=pairJobs z.1 K j.val (forgetPair (es.get j)) := by
    simp only [chainPlan,List.map_append,List.map_replicate,List.map_cons,List.map_nil,pairJobs,labelJob,code,chain_label_index,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    rfl
  constructor
  · change ((tilePlan K as.get _ _).map (labelJob code))=wireJobs z K
    have aligned : wireJobs z K=((es.map forgetPair).zipIdx.flatMap (fun q => pairJobs z.1 K q.2 q.1)++(as.map Fin.val).map (fun u => (Kind.single,u))) := by rw [he,hx]; rfl
    rw [aligned]; unfold tilePlan; rw [List.map_append,List.map_flatMap,List.zipIdx_map,List.flatMap_map,List.map_map]
    congr 1
    · change (List.finRange es.length).flatMap (fun j => (chainPlan K (fun i => (es.get i).1) (fun i => (es.get i).2) j).map (labelJob code))=_
      simp_rw [u_eq]; exact flat_indices es (fun j e => pairJobs z.1 K j (forgetPair e))
    · rw [List.map_ofFn]; exact List.ofFn_getElem_eq_map as (fun a => (Kind.single,a.val))
  · change seedRows (fun j => (es.get j).1) (fun j => (es.get j).2)=wireSeeds z
    unfold seedRows wireSeeds
    rw [←he,List.zipIdx_map,List.flatMap_map]
    exact flat_indices es (fun j e => seedJob z.1 j (forgetPair e))

theorem listed_with_padding {V : Type} [DecidableEq V] {m : ℕ} (lab : V ≃ Fin m) (G : OrderedGraph V)
    (es : List EdgeLabel) (spec : listsGraph (fun i => (lab i).val) G es) (N : ℕ) :
    let L := (lab.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv
    listsGraph (fun i => (L i).val) (disjointGraph G (isolatedGraph N).graph) es := by
  have edges : (disjointGraph G (isolatedGraph N).graph).edges=G.edges.map (mapPair (Function.Embedding.inl (β:=Fin N))) := by
    simp [disjointGraph,isolatedGraph]
  refine ⟨by rw [edges,Finset.card_map,spec.1],?_⟩
  intro e; rw [edges,spec.2]
  constructor
  · rintro ⟨q,h,rfl⟩; exact ⟨_,Finset.mem_map.mpr ⟨q,h,rfl⟩,rfl⟩
  · rintro ⟨q,h,rfl⟩; obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h; exact ⟨p,hp,rfl⟩

theorem sorted_edge_listing {V : Type} [DecidableEq V] {m : ℕ} (lab : V ≃ Fin m) (D : OrderedGraph V)
    (es : List EdgeLabel) (spec : listsGraph (fun i => (lab i).val) D es) :
    es.Perm (sortedGraphEdges (relabel lab D)) := by
  let code : V ↪ ℕ := lab.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have h := listed_graph_nodup code D es spec
  let H := relabel lab D
  have right : (sortedGraphEdges H).Nodup := (exported_legality lab D 0 1 (by norm_num)).1.1
  apply (List.perm_ext_iff_of_nodup h right).mpr
  intro e; rw [spec.2]
  simp only [sortedGraphEdges,H,relabel,List.mem_map,Finset.mem_sort,Finset.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,by simp [mapPair]⟩
  · rintro ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,eq⟩
    exact ⟨q,hq,by simpa [mapPair] using eq.symm⟩
set_option maxHeartbeats 950000 in
theorem wire_listing_correct (z : OccWire) (legal : legalOcc z) :
    let K := countK z; let k := outerExp z
    initialBoundary z K k+N z=(simulateWire (N z) z).1 ∧
    (wireRowList z K k).Perm (simulateWire (N z) z).2.1 := by
  let K := countK z; let k := outerExp z
  let as := linearLabels z.1 z.2.1
  let es := pairLabels z.1 z.2.2.1
  let u := fun j => (es.get j).1; let v := fun j => (es.get j).2
  let lab := chainSiteLabels z.1 es.length
  let uses := (assemblyRequests K as.get u v).map (fieldUse (epsilon z/(K+1)))
  let endLab := outputNumbering lab (chainGraph u v) uses
  obtain ⟨hw,hp⟩ := legal_label_maps z legal
  have m : as.length=z.2.1.length := by simpa only [List.length_map,as] using congrArg List.length hw
  have M : es.length=z.2.2.1.length := by simpa only [List.length_map,es] using congrArg List.length hp
  have eqε : portTolerance as.length es.length (chainScale K) (sourceGap z)=epsilon z := by rw [m,M]; rfl
  have wrap : simulateWire (N z) z=
      exportGraph ((endLab.2.sumCongr (Equiv.refl (Fin (N z)))).trans finSumFinEquiv)
        (disjointGraph (applyPorts (chainGraph u v) uses).network.graph (isolatedGraph (N z)).graph)
        (assemblyOffset K (epsilon z) as.get u v+chainAlpha (chainScale K)*z.2.2.2.1.value+chainAlpha (chainScale K)*sourceGap z/16)
        (assemblyOffset K (epsilon z) as.get u v+chainAlpha (chainScale K)*z.2.2.2.2.value-chainAlpha (chainScale K)*sourceGap z/16) := by
    let output (ep : ℚ) :=
      let ps := (assemblyRequests K as.get u v).map (fieldUse (ep/(K+1)))
      let G := applyPorts (chainGraph u v) ps
      let l := outputNumbering lab (chainGraph u v) ps
      let α := chainAlpha (chainScale K); let β := assemblyOffset K ep as.get u v
      exportGraph ((l.2.sumCongr (Equiv.refl (Fin (N z)))).trans finSumFinEquiv)
        (disjointGraph G.network.graph (isolatedGraph (N z)).graph)
        (β+α*z.2.2.2.1.value+α*sourceGap z/16) (β+α*z.2.2.2.2.value-α*sourceGap z/16)
    exact congrArg output eqε
  have size := (occurrence_wire_counts _ z (decode_written occurrence_codec _)).1
  have hK : 20≤K := (precision_for_occurrences (N z) (sourceGap z) size (sub_pos.mpr legal.2.2)).1
  have list := forward_listed_graph lab (chainGraph u v) (seedRows u v) (seed_edge_rows u v) K k (tilePlan K as.get u v)
  have eqU : (tilePlan K as.get u v).map (typedUse K k)=uses := uses_for_plan K _ hK as.get u v
  dsimp only at list
  rw [eqU] at list
  obtain ⟨coords,seeds⟩ := wire_plan_and_seed z legal K
  change (tilePlan K as.get u v).map (labelJob (fun i => (lab i).val))=wireJobs z K at coords
  change seedRows u v=wireSeeds z at seeds
  rw [coords,seeds] at list
  have startEq : z.1+es.length*2=z.1+2*z.2.2.1.length := by rw [M,Nat.mul_comm]
  have numEq := congrArg (fun a => a+freshSum K k (wireJobs z K)) startEq
  rw [numEq] at list
  have final := listed_with_padding endLab.2 _ _ list.2.2 (N z)
  rw [wrap]
  exact ⟨congrArg (·+N z) list.1,sorted_edge_listing _ _ _ final⟩

end HYM072.OccurrenceTiles
