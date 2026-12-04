import Formal.TileSchedule
import Formal.Proof.TileCache
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows
attribute [local irreducible] tilePort tileSetting tileRows calibratePort makePort
set_option maxHeartbeats 800000

theorem forward_row_append (K k start : ℕ) (xs ys : List Job) :
    forwardRows K k start (xs++ys)=forwardRows K k start xs++forwardRows K k (start-freshSum K k xs) ys := by
  induction xs generalizing start with
  | nil => simp [forwardRows,freshSum]
  | cons p xs ih => simp only [List.cons_append,forwardRows,ih,List.append_assoc,freshSum,List.map_cons,List.sum_cons,Nat.sub_add_eq]

private theorem rotate_chunks {V : Type} [DecidableEq V] (code : V → ℕ) (D : OrderedGraph V) (a b c : List EdgeLabel)
    (spec : listsGraph code D (a++b++c)) : listsGraph code D (a++(c++b)) := by
  exact ⟨by simpa only [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using spec.1,
    fun e => by simpa only [List.mem_append,or_assoc,or_comm,or_left_comm] using spec.2 e⟩

theorem forward_listed_graph {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (lab : V ≃ Fin m) (D : OrderedGraph V) (seed : List EdgeLabel) (before : listsGraph (fun i => (lab i).val) D seed)
    (K k : ℕ) (ps : List (Kind × V)) :
    let uses := ps.map (typedUse K k)
    let jobs := ps.map (labelJob (fun i => (lab i).val))
    let endPos := m+freshSum K k jobs
    let lab' := outputNumbering lab D uses
    endPos=lab'.1 ∧ (∀ i,(lab'.2 ((applyPorts D uses).work i)).val=(lab i).val) ∧
    listsGraph (fun x => (lab'.2 x).val) (applyPorts D uses).network.graph (seed++forwardRows K k endPos jobs) := by
  induction ps with
  | nil => exact ⟨by change m+0=m; omega,fun _ => rfl,by change listsGraph (fun i => (lab i).val) D (seed++[]); simpa only [List.append_nil] using before⟩
  | cons p ps ih =>
    let uses := ps.map (typedUse K k)
    let jobs := ps.map (labelJob (fun i => (lab i).val))
    let n := m+freshSum K k jobs
    let u := typedUse K k p
    let lab' := outputNumbering lab D uses
    let out := applyPorts D uses
    obtain ⟨h,work,rows⟩ := ih
    have count : m+freshSum K k ((labelJob (fun i => (lab i).val) p)::jobs)=n+u.port.fresh := by
      simp [freshSum,n,u,typedUse,labelJob,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have add := attached_rows lab'.2 out.network.graph (out.work u.site) u.port (seed++forwardRows K k n jobs)
      (tileRows K k p.1) rows (tile_edges K k p.1)
    have loc : (lab'.2 (out.work u.site)).val=(lab p.2).val := work _
    have hn : lab'.1=n := h.symm
    have coordEq := congrArg₂ (fun c offset => placedAt c offset (tileRows K k p.1)) loc hn
    rw [coordEq] at add
    have coord : m+freshSum K k ((labelJob (fun i => (lab i).val) p)::jobs)-(tilePort K k p.1).fresh=n := by
      rw [count]; exact Nat.add_sub_cancel ..
    dsimp only [List.map_cons,outputNumbering,applyPorts]
    refine ⟨count.trans (congrArg (·+u.port.fresh) h),?_,?_⟩
    · intro i; exact work i
    let cursor := m+freshSum K k ((labelJob (fun i => (lab i).val) p)::jobs)-(tilePort K k p.1).fresh
    change listsGraph _ _ (seed++(placedAt (lab p.2).val cursor (tileRows K k p.1)++forwardRows K k cursor jobs))
    change cursor=n at coord
    rw [coord]
    exact rotate_chunks _ _ _ _ _ add

theorem uses_for_plan (K : ℕ) (τ : ℚ) (hk : 20≤K) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (tilePlan K w u v).map (typedUse K (tolerancePower (200/τ)))=(assemblyRequests K w u v).map (fieldUse τ) := by
  rw [←plan_requests,List.map_map]
  apply congrArg (fun f => (tilePlan K w u v).map f); funext q
  exact congrArg (fun p => PortUse.mk q.2 (angle K q.1) (axis K q.1) p) (allocated_tile K τ hk q).symm

theorem tile_plan_total {A : Type} [AddCommMonoid A] (f : Kind → A) (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    ((tilePlan K w u v).map (fun q => f q.1)).sum=totalByKind m M K f := by
  have pair (j : Fin M) : ((chainPlan K u v j).map (fun q => f q.1)).sum=(2*K) • f .clamp+f .left+f .right := by
    simp [chainPlan,two_mul,add_nsmul,add_assoc]
  have flat (js : List (Fin M)) :
      ((js.flatMap (chainPlan K u v)).map (fun q => f q.1)).sum=js.length • ((2*K) • f .clamp+f .left+f .right) := by
    induction js with
    | nil => simp
    | cons j js ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,succ_nsmul,pair,ih]; ac_rfl
  simp only [tilePlan,List.map_append,List.sum_append,flat,List.length_finRange,List.map_ofFn]
  simp [totalByKind,List.sum_ofFn,add_comm]

end HYM072.OccurrenceTiles
