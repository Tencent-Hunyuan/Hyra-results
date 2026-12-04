import Formal.TimedMachine

namespace HYM072
open Turing
namespace TimedMachine
open PolynomialClock (Port tape)

theorem polynomial_clock_preparation (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ) (w : List (tm.Γ tm.k₀)) :
    (clockTick (machine tm blank C d))^[2*w.length+2] (initList (machine tm blank C d) w)=
      timerCfg tm d w ⟨some (PolynomialClock.start d),false,tape d w.length 0⟩ := by
  sorry


theorem timed_machine_cutoff (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ)
    (fallback : List (tm.Γ tm.k₁)) (w : List (tm.Γ tm.k₀)) :
    let out := (clockTick (machine tm blank C d))^[elapsed C d w.length] (initList (machine tm blank C d) w)
    out.l=none ∧ (if out.var.1.2 then out.stk (.inl tm.k₁) else fallback)=
      clockedOutput tm (fun n => C*(n+1)^d) fallback w := by
  sorry


theorem timed_machine_polynomial (C d N : ℕ) : elapsed C d N≤(C+2*d+4)*(N+1)^(d+1) := by
  sorry

end TimedMachine
end HYM072
