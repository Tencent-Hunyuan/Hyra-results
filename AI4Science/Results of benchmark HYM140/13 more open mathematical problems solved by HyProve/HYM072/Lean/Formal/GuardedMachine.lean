import Model
import Formal.MachineCleanup
namespace HYM072
namespace GuardedMachine
open Turing

abbrev Q (tm : FinTM2) := Option tm.Λ
abbrev V (tm : FinTM2) := tm.σ × Bool
abbrev Code (tm : FinTM2) := TM2.Stmt tm.Γ (Q tm) (V tm)

def lift (tm : FinTM2) : tm.Stmt → Code tm
  | .push k f p => .push k (f ∘ Prod.fst) (lift tm p)
  | .pop k f p => .pop k (fun s b => (f s.1 b,s.2)) (lift tm p)
  | .peek k f p => .peek k (fun s b => (f s.1 b,s.2)) (lift tm p)
  | .load f p => .load (fun s => (f s.1,s.2)) (lift tm p)
  | .branch f p q => .branch (f ∘ Prod.fst) (lift tm p) (lift tm q)
  | .goto f => .goto (fun s => some (f s.1))
  | .halt => .halt

def machine (tm : FinTM2) (test : tm.Γ tm.k₀ → Bool) : FinTM2 := by
  letI := tm.σFin
  letI := tm.ΛFin
  exact { K:=tm.K, kFin:=tm.kFin, k₀:=tm.k₀, k₁:=tm.k₁, Γ:=tm.Γ, Γk₀Fin:=tm.Γk₀Fin
          Λ:=Q tm, main:=none, σ:=V tm, initialState:=(tm.initialState,false)
          m:=fun
            | none => .pop tm.k₀ (fun s a => (s.1,(a.map test).getD false))
                (.branch Prod.snd (.goto (fun _ => some tm.main)) .halt)
            | some q => lift tm (tm.m q) }

def embedded (tm : FinTM2) (test : tm.Γ tm.k₀ → Bool) (c : tm.Cfg) : (machine tm test).Cfg :=
  ⟨c.l.map some,(c.var,true),c.stk⟩

def choose (f : Bits → Bits) (fall raw : Bits) := if raw.head?.getD false then f raw.tail else fall

end GuardedMachine
end HYM072
