import Formal.Clock
import Mathlib.Tactic
namespace HYM072
open Turing StateTransition

theorem clock_tick_of_execution (tm : FinTM2) (a b : tm.Cfg) (k : ℕ)
    (h : (flip Option.bind tm.step)^[k] (some a) = some b) :
    (clockTick tm)^[k] a = b := by
  induction k generalizing b with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases prev : (flip Option.bind tm.step)^[k] (some a) with
    | none => simp only [flip,prev,Option.bind_none,reduceCtorEq] at h
    | some c =>
      rw [ih c prev]
      simp only [prev,flip,Option.bind_some] at h
      unfold clockTick
      rw [h]; rfl

theorem clocked_output_agrees (tm : FinTM2) (budget : ℕ → ℕ)
    (fallback out : List (tm.Γ tm.k₁)) (w : List (tm.Γ tm.k₀))
    (halts : TM2OutputsInTime tm w (some out) (budget w.length)) :
    clockedOutput tm budget fallback w = out := by
  have reaches := clock_tick_of_execution tm (initList tm w) (haltList tm out) halts.steps halts.evals_in_steps
  have idle : clockTick tm (haltList tm out) = haltList tm out := rfl
  have cuts : budget w.length = (budget w.length-halts.steps)+halts.steps := by
    have bound := halts.steps_le_m
    omega
  unfold clockedOutput
  rw [cuts,Function.iterate_add_apply,reaches,Function.iterate_fixed idle]
  simp [haltList]

theorem clocked_promise_reduction (tm : FinTM2) (C d : ℕ)
    (fallback : List (tm.Γ tm.k₁)) (P : List (tm.Γ tm.k₀) → Prop)
    (f : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁))
    (bounded : ∀ w, P w → TM2OutputsInTime tm w (some (f w)) (C*(w.length+1)^d)) :
    ∀ w, P w → clockedOutput tm (fun n => C*(n+1)^d) fallback w = f w := by
  intro w hp
  exact clocked_output_agrees _ _ _ _ _ (bounded w hp)

end HYM072
