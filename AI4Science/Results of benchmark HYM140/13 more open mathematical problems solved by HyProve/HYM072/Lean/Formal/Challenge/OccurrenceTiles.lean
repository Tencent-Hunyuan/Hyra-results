import Formal.OccurrenceTiles

namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows
variable {n m M : ℕ}

theorem plan_requests (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (tilePlan K w u v).map (request K)=assemblyRequests K w u v := by
  sorry


theorem all_kind_ranges (K : ℕ) (hK : 20≤K) (t : Kind) :
    0≤angle K t ∧ angle K t≤1 ∧ |axis K t|≤100 := by
  sorry


theorem tile_calibration (K k : ℕ) (hk : 20≤K) (t : Kind) :
    calibratePort (angle K t) (axis K t) (k+9)=some (tileSetting K k t) := by
  sorry


theorem allocated_tile (K : ℕ) (τ : ℚ) (hK : 20≤K) (q : Kind × V) :
    (fieldUse τ (request K q)).port=tilePort K (tolerancePower (200/τ)) q.1 := by
  sorry


theorem tile_edges (K k : ℕ) (t : Kind) :
    listsGraph localCode (tilePort K k t).graph (tileRows K k t) := by
  sorry


theorem chain_label_index (j : Fin M) (b : Bool) :
    (chainSiteLabels n M (.inr (j,b))).val=n+2*j.val+b.toNat := by
  sorry


theorem seed_edge_rows (u v : Fin M → Fin n) :
    listsGraph (fun x => (chainSiteLabels n M x).val) (chainGraph u v) (seedRows u v) := by
  sorry

end HYM072.OccurrenceTiles
