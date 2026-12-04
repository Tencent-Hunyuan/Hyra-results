import Formal.FormulaCompiler

namespace HYM072
namespace Circuit

theorem compiled_gate_valid (e : Expr ι) (f : ι→ℕ) (t : ℕ) (low : ∀ i, f i < t) :
    ∀ g∈e.compile f t, g.Valid := by
  sorry


theorem compiled_wires (e : Expr ι) (f : ι→ℕ) (t j : ℕ) (hf : ∀ i, j≠f i)
    (outside : j < t ∨ t+e.nodes ≤ j) : ∀ g∈e.compile f t, ¬g.Uses j := by
  sorry


theorem compiled_value (e : Expr ι) (f : ι→ℕ) (t : ℕ) (s : State)
    (low : ∀ i, f i < t) (clean : ∀ i, t ≤ i → i < t+e.nodes → s i=false) :
    run (e.compile f t) s t=e.eval (s ∘ f) := by
  sorry


theorem run_commutes_with_idle_wire (p : List Gate) (o : ℕ) (v : Bool) (s : State)
    (unused : ∀ g∈p, ¬g.Uses o) : run p (xorAt o v s)=xorAt o v (run p s) := by
  sorry


theorem clean_formula_oracle (e : Expr ι) (f : ι→ℕ) (t o : ℕ) (s : State)
    (low : ∀ i, f i < t) (fresh : ∀ i, o≠f i) (out : o < t)
    (clean : ∀ i, t ≤ i → i < t+e.nodes → s i=false) :
    run (e.xorInto f t o) s=xorAt o (e.eval (s ∘ f)) s ∧
    (e.xorInto f t o).length ≤ 6*e.nodes+1 := by
  sorry

end Circuit
end HYM072
