import Formal.TileSchedule

namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows
attribute [local irreducible] tilePort tileSetting tileRows calibratePort makePort
set_option maxHeartbeats 800000

theorem forward_row_append (K k start : ℕ) (xs ys : List Job) :
    forwardRows K k start (xs++ys)=forwardRows K k start xs++forwardRows K k (start-freshSum K k xs) ys := by
  sorry


theorem forward_listed_graph {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (lab : V ≃ Fin m) (D : OrderedGraph V) (seed : List EdgeLabel) (before : listsGraph (fun i => (lab i).val) D seed)
    (K k : ℕ) (ps : List (Kind × V)) :
    let uses := ps.map (typedUse K k)
    let jobs := ps.map (labelJob (fun i => (lab i).val))
    let endPos := m+freshSum K k jobs
    let lab' := outputNumbering lab D uses
    endPos=lab'.1 ∧ (∀ i,(lab'.2 ((applyPorts D uses).work i)).val=(lab i).val) ∧
    listsGraph (fun x => (lab'.2 x).val) (applyPorts D uses).network.graph (seed++forwardRows K k endPos jobs) := by
  sorry


theorem uses_for_plan (K : ℕ) (τ : ℚ) (hk : 20≤K) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (tilePlan K w u v).map (typedUse K (tolerancePower (200/τ)))=(assemblyRequests K w u v).map (fieldUse τ) := by
  sorry


theorem tile_plan_total {A : Type} [AddCommMonoid A] (f : Kind → A) (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    ((tilePlan K w u v).map (fun q => f q.1)).sum=totalByKind m M K f := by
  sorry

end HYM072.OccurrenceTiles
