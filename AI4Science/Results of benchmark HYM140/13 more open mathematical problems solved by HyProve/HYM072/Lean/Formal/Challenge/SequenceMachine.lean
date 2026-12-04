import Formal.SequenceMachine

namespace HYM072
namespace SequenceMachine
open Turing
open MachineCleanup (Run)

theorem seq_run (tm : FinTM2) {s t u : tm.Cfg} {i j : ℕ} (a : Run tm s i t) (b : Run tm t j u) :
    Run tm s (i+j) u := by
  sorry


theorem transport (a b : FinTM2) (wrap : a.Cfg → b.Cfg)
    (step : ∀ s t, a.step s=some t → b.step (wrap s)=some (wrap t)) (n : ℕ) (s t : a.Cfg)
    (h : Run a s n t) : Run b (wrap s) n (wrap t) := by
  sorry


theorem init_rd (a : FinTM2) (w : List (a.Γ a.k₀)) : (initList a w).stk a.k₀=w := by
  sorry


theorem halt_rd (a : FinTM2) (w : List (a.Γ a.k₁)) : (haltList a w).stk a.k₁=w := by
  sorry


theorem init_up (a : FinTM2) (x y : List (a.Γ a.k₀)) :
    Function.update (initList a x).stk a.k₀ y=(initList a y).stk := by
  sorry


theorem halt_up (a : FinTM2) (x y : List (a.Γ a.k₁)) :
    Function.update (haltList a x).stk a.k₁ y=(haltList a y).stk := by
  sorry


theorem sequential_machine_output (a b : FinTM2) (e : a.Γ a.k₁ ≃ b.Γ b.k₀) (blank : b.Γ b.k₀)
    (x : List (a.Γ a.k₀)) (y : List (a.Γ a.k₁)) (z : List (b.Γ b.k₁)) (m n : ℕ)
    (first : TM2OutputsInTime a x (some y) m) (last : TM2OutputsInTime b (y.map e) (some z) n) :
    Nonempty (TM2OutputsInTime (machine a b e blank) x (some z) (m+(2*y.length+2)+n)) := by
  sorry


theorem output_size_from_steps (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (y : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm x (some y) m) :
    y.length≤x.length+m*MachineCleanup.maxPush tm := by
  sorry


theorem polynomial_time_composition {A B D X Y Z : Type}
    (input : A → List X) (mid : B → List Y) (output : D → List Z) (blank : Y)
    (f : A → B) (g : B → D)
    (F : TM2ComputableInPolyTime input mid f) (G : TM2ComputableInPolyTime mid output g) :
    Nonempty (TM2ComputableInPolyTime input output (g ∘ f)) := by
  sorry

end SequenceMachine
end HYM072
