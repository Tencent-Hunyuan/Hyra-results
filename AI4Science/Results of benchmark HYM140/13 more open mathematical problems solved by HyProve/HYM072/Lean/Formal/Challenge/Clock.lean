import Formal.Clock

namespace HYM072
open Turing StateTransition

theorem clock_tick_of_execution (tm : FinTM2) (a b : tm.Cfg) (k : ℕ)
    (h : (flip Option.bind tm.step)^[k] (some a) = some b) :
    (clockTick tm)^[k] a = b := by
  sorry


theorem clocked_output_agrees (tm : FinTM2) (budget : ℕ → ℕ)
    (fallback out : List (tm.Γ tm.k₁)) (w : List (tm.Γ tm.k₀))
    (halts : TM2OutputsInTime tm w (some out) (budget w.length)) :
    clockedOutput tm budget fallback w = out := by
  sorry


theorem clocked_promise_reduction (tm : FinTM2) (C d : ℕ)
    (fallback : List (tm.Γ tm.k₁)) (P : List (tm.Γ tm.k₀) → Prop)
    (f : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁))
    (bounded : ∀ w, P w → TM2OutputsInTime tm w (some (f w)) (C*(w.length+1)^d)) :
    ∀ w, P w → clockedOutput tm (fun n => C*(n+1)^d) fallback w = f w := by
  sorry

end HYM072
