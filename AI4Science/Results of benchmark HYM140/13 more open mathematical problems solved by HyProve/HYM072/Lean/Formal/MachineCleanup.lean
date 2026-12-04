import Formal.TimedMachine
import Mathlib.Data.Fintype.EquivFin

namespace HYM072
namespace MachineCleanup
open Turing

def count (tm : FinTM2) := @Fintype.card tm.K tm.kFin
noncomputable def order (tm : FinTM2) : tm.K ≃ Fin (count tm) := @Fintype.equivFin tm.K tm.kFin
abbrev Q (tm : FinTM2) := tm.Λ ⊕ Fin (count tm+1)
abbrev V (tm : FinTM2) := tm.σ × Bool
abbrev Code (tm : FinTM2) := TM2.Stmt tm.Γ (Q tm) (V tm)
abbrev Config (tm : FinTM2) := TM2.Cfg tm.Γ (Q tm) (V tm)

def first (tm : FinTM2) : Fin (count tm+1) := ⟨count tm,Nat.lt_succ_self _⟩

def redirect (tm : FinTM2) : tm.Stmt → Code tm
  | .push k f p => .push k (f ∘ Prod.fst) (redirect tm p)
  | .peek k f p => .peek k (fun s a => (f s.1 a,false)) (redirect tm p)
  | .pop k f p => .pop k (fun s a => (f s.1 a,false)) (redirect tm p)
  | .load f p => .load (fun s => (f s.1,false)) (redirect tm p)
  | .branch f p q => .branch (f ∘ Prod.fst) (redirect tm p) (redirect tm q)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (first tm))

def appendFallback (tm : FinTM2) (word : List (tm.Γ tm.k₁)) (next : Code tm) :=
  word.foldl (fun p b => .push tm.k₁ (fun _ => b) p) next

noncomputable def cleanup (tm : FinTM2) (keep : tm.σ → Bool) (fallback : List (tm.Γ tm.k₁))
    (j : Fin (count tm+1)) : Code tm :=
  if h : j.val=0 then
    let stop := TM2.Stmt.load (fun _ : V tm => (tm.initialState,false)) .halt
    .branch (keep ∘ Prod.fst) stop (appendFallback tm fallback stop)
  else
    let idx : Fin (count tm) := ⟨j.val-1,by omega⟩
    let k := (order tm).symm idx
    let next := TM2.Stmt.goto (fun _ : V tm => (Sum.inr idx.castSucc : Q tm))
    let erase := TM2.Stmt.pop k (fun s a => (s.1,a.isSome))
      (.branch Prod.snd (.goto (fun _ => Sum.inr j)) next)
    if k=tm.k₁ then .branch (keep ∘ Prod.fst) next erase else erase

noncomputable def machine (tm : FinTM2) (keep : tm.σ → Bool) (fallback : List (tm.Γ tm.k₁)) : FinTM2 := by
  letI := tm.ΛFin
  letI := tm.σFin
  exact { K := tm.K, kFin := tm.kFin, k₀ := tm.k₀, k₁ := tm.k₁, Γ := tm.Γ,
          Γk₀Fin := tm.Γk₀Fin, Λ := Q tm, main := .inl tm.main, σ := V tm,
          initialState := (tm.initialState,false),
          m := Sum.elim (fun l => redirect tm (tm.m l)) (cleanup tm keep fallback) }

def pushes (tm : FinTM2) : tm.Stmt → ℕ
  | .push _ _ p => pushes tm p+1
  | .peek _ _ p | .pop _ _ p | .load _ p => pushes tm p
  | .branch _ p q => max (pushes tm p) (pushes tm q)
  | .goto _ | .halt => 0

def maxPush (tm : FinTM2) := letI := tm.ΛFin; Finset.univ.sup (fun l => pushes tm (tm.m l))

def copyCfg (tm : FinTM2) (c : tm.Cfg) : Config tm :=
  ⟨some (c.l.elim (.inr (first tm)) Sum.inl),(c.var,false),c.stk⟩

def cleanCfg (tm : FinTM2) (j : Fin (count tm+1)) (v : tm.σ) (b : Bool)
    (ts : ∀ k,List (tm.Γ k)) : Config tm := ⟨some (.inr j),(v,b),ts⟩

/-- Exact finite sequence of TM2 transitions, with no stuttering after termination. -/
def Run (tm : FinTM2) (s : tm.Cfg) (n : ℕ) (t : tm.Cfg) :=
  (flip Option.bind tm.step)^[n] (some s)=some t

end MachineCleanup
end HYM072
