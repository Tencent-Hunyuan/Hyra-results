import Formal.MachineCleanup

namespace HYM072
namespace MachineCleanup
open Turing

theorem bounded_stack_growth (tm : FinTM2) (w : List (tm.Γ tm.k₀)) (T : ℕ) (k : tm.K) :
    (((clockTick tm)^[T] (initList tm w)).stk k).length ≤ w.length+T*maxPush tm := by
  sorry


theorem clean_machine_output (tm : FinTM2) (keep : tm.σ → Bool) (fall : List (tm.Γ tm.k₁))
    (T : ℕ) (w : List (tm.Γ tm.k₀)) (halted : ((clockTick tm)^[T] (initList tm w)).l=none) :
    let z := (clockTick tm)^[T] (initList tm w)
    Nonempty (TM2OutputsInTime (machine tm keep fall) w (some (if keep z.var then z.stk tm.k₁ else fall))
      (T+count tm*(w.length+T*maxPush tm+1)+1)) := by
  sorry


theorem polynomial_clocked_function (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ)
    (fall : List (tm.Γ tm.k₁)) :
    Nonempty (TM2ComputableInPolyTime id id (clockedOutput tm (fun n => C*(n+1)^d) fall)) := by
  sorry


theorem totalize_promise_machine (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ)
    (fall : List (tm.Γ tm.k₁)) (promise : List (tm.Γ tm.k₀) → Prop)
    (f : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁))
    (time : ∀ w, promise w → TM2OutputsInTime tm w (some (f w)) (C*(w.length+1)^d)) :
    ∃ g : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁),
      Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w, promise w → g w=f w := by
  sorry

end MachineCleanup
end HYM072
