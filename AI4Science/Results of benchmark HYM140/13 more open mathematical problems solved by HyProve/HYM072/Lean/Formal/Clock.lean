import Mathlib.Computability.TuringMachine.Computable

namespace HYM072
open Turing

/-- Simulate one machine transition and keep the terminal configuration once reached. -/
def clockTick (machine : FinTM2) (c : machine.Cfg) : machine.Cfg :=
  (machine.step c).getD c

/-- Truncate a machine to a fixed input-length budget. The idle terminal state
preserves the output stack for the remainder of the budget. -/
def clockedOutput (machine : FinTM2) (budget : ℕ → ℕ)
    (fallback : List (machine.Γ machine.k₁)) (w : List (machine.Γ machine.k₀)) :=
  let c := (clockTick machine)^[budget w.length] (initList machine w)
  match c.l with
  | none => c.stk machine.k₁
  | some _ => fallback
end HYM072
