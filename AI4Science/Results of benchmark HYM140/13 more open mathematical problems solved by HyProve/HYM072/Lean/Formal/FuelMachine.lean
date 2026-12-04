import Formal.Clock
namespace HYM072
open Turing
abbrev FuelIndex (tm : FinTM2) := tm.K ⊕ Unit
def fuelAlphabet (tm : FinTM2) : FuelIndex tm→Type := Sum.elim tm.Γ (fun _ => Unit)

def fuelStacks (tm : FinTM2) (s : ∀ i,List (tm.Γ i)) (fuel : List Unit) :
    ∀ k,List (fuelAlphabet tm k)
  | .inl i => s i
  | .inr _ => fuel

def liftStatement (tm : FinTM2) : tm.Stmt→TM2.Stmt (fuelAlphabet tm) tm.Λ (tm.σ × Bool)
  | .push k f next => .push (.inl k) (fun v => f v.1) (liftStatement tm next)
  | .peek k f next => .peek (.inl k) (fun v x => (f v.1 x,v.2)) (liftStatement tm next)
  | .pop k f next => .pop (.inl k) (fun v x => (f v.1 x,v.2)) (liftStatement tm next)
  | .load f next => .load (fun v => (f v.1,v.2)) (liftStatement tm next)
  | .branch f yes no => .branch (fun v => f v.1) (liftStatement tm yes) (liftStatement tm no)
  | .goto f => .goto (fun v => f v.1)
  | .halt => .load (fun v => (v.1,true)) .halt

def fuelMachine (tm : FinTM2) : FinTM2 where
  K := FuelIndex tm
  k₀ := .inl tm.k₀
  k₁ := .inl tm.k₁
  Γ := fuelAlphabet tm
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ × Bool
  σFin := @instFintypeProd _ _ tm.σFin inferInstance
  initialState := (tm.initialState,false)
  Γk₀Fin := tm.Γk₀Fin
  kFin := @instFintypeSum _ _ tm.kFin inferInstance
  m l := .pop (.inr ()) (fun v fuel => (v.1,fuel.isSome))
    (.branch Prod.snd (.load (fun v => (v.1,false)) (liftStatement tm (tm.m l))) .halt)

def stagedCfg (tm : FinTM2) (c : tm.Cfg) (f : ℕ) : (fuelMachine tm).Cfg :=
  ⟨c.l,(c.var,c.l.isNone),fuelStacks tm c.stk (List.replicate f ())⟩

def fuelResult (tm : FinTM2) (c : (fuelMachine tm).Cfg) (fallback : List (tm.Γ tm.k₁)) :=
  if c.var.2 then c.stk (.inl tm.k₁) else fallback
end HYM072
