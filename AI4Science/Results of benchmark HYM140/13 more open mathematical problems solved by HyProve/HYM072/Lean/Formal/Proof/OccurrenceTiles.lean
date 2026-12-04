import Formal.OccurrenceTiles
import Formal.Proof.PlacedEdgeRows
import Formal.Proof.PortMetadata
import Formal.Proof.OccurrenceGraph
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows
variable {n m M : ℕ}

theorem plan_requests (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (tilePlan K w u v).map (request K)=assemblyRequests K w u v := by
  simp [tilePlan,assemblyRequests,List.map_flatMap,Function.comp_def,chainPlan,chainRequests,request,List.map_ofFn,angle,axis]
  congr 1; funext j; simp [chainRequests,List.append_assoc]

theorem all_kind_ranges (K : ℕ) (hK : 20≤K) (t : Kind) :
    0≤angle K t ∧ angle K t≤1 ∧ |axis K t|≤100 := by
  let z := fun _ : Fin 1 => (0 : Fin 1)
  have h (q : Kind × ChainSites 1 1) (hq : q∈tilePlan K z z z) := requests_in_range K hK z z z (request K q)
    ((plan_requests K z z z) ▸ List.mem_map_of_mem (f:=request K) hq)
  have a : K≠0 := by omega
  cases t with
  | clamp => norm_num [angle,axis]
  | single => exact h (.single,.inl 0) (by simp [tilePlan,z,List.mem_ofFn])
  | left => exact h (.left,.inl 0) (by simp [tilePlan,z,chainPlan])
  | right => exact h (.right,.inl 0) (by simp [tilePlan,z,chainPlan])

theorem tile_calibration (K k : ℕ) (hk : 20≤K) (t : Kind) :
    calibratePort (angle K t) (axis K t) (k+9)=some (tileSetting K k t) := by
  obtain ⟨p,l,r⟩ := all_kind_ranges K hk t
  obtain ⟨s,eq,_⟩ := calibrated_port_parameters (angle K t) (axis K t) (k+9) p l r
  simp [tileSetting,eq]

theorem allocated_tile (K : ℕ) (τ : ℚ) (hK : 20≤K) (q : Kind × V) :
    (fieldUse τ (request K q)).port=tilePort K (tolerancePower (200/τ)) q.1 := by
  simp only [fieldUse,request,makePort,tile_calibration K _ hK,Option.map_some,Option.getD_some,tilePort]

theorem tile_edges (K k : ℕ) (t : Kind) :
    listsGraph localCode (tilePort K k t).graph (tileRows K k t) := by
  have h := rows_for_assembled_port (tileSetting K k t) k
  simpa only [tileRows,numericRows,tilePort,pow_add,show 2^7=(128:ℕ) by decide,Nat.mul_comm (2^k) 128,Nat.cast_pow,Nat.cast_ofNat] using h

theorem chain_label_index (j : Fin M) (b : Bool) :
    (chainSiteLabels n M (.inr (j,b))).val=n+2*j.val+b.toNat := by
  cases b <;> change n+(_+2*j.val)=_ <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem chain_label_base (i : Fin n) : (chainSiteLabels n M (.inl i)).val=i.val := rfl

theorem seed_edge_rows (u v : Fin M → Fin n) :
    listsGraph (fun x => (chainSiteLabels n M x).val) (chainGraph u v) (seedRows u v) := by
  constructor
  · simp [seedRows,List.length_flatMap,Function.comp_def,chain_graph_edges,Nat.mul_comm]
  · intro e; simp only [seedRows,List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false,
      chainGraph,Finset.mem_image,Finset.mem_univ]
    constructor
    · rintro ⟨j,h|h|h⟩
      · exact ⟨_,⟨(j,0),rfl⟩,by simpa [chainPair,chain_label_index,chain_label_base] using h⟩
      · exact ⟨_,⟨(j,1),rfl⟩,by simpa [chainPair,chain_label_index,chain_label_base] using h⟩
      · exact ⟨_,⟨(j,2),rfl⟩,by simpa [chainPair,chain_label_index,chain_label_base] using h⟩
    · rintro ⟨e,⟨⟨j,i⟩,rfl⟩,rfl⟩
      refine ⟨j,?_⟩; fin_cases i <;> simp [chainPair,chain_label_index,chain_label_base]

end HYM072.OccurrenceTiles
