import Formal.ReversibleCircuit

namespace HYM072
namespace Circuit

theorem program_append (p q : List Gate) (s : State) : run (p++q) s=run q (run p s) := by
  sorry


theorem gate_inverse (g : Gate) (h : g.Valid) (s : State) : g.act (g.act s)=s := by
  sorry


theorem program_reverse (p : List Gate) (h : ∀ g∈p, g.Valid) (s : State) : run p.reverse (run p s)=s := by
  sorry


theorem binary_gates (op : BinOp) (a b t : ℕ) (ha : a≠t) (hb : b≠t) (s : State) :
    run (op.gates a b t) s t = (s t ^^ op.apply (s a) (s b)) := by
  sorry


theorem nodes_positive (e : Expr ι) : 0<e.nodes := by
  sorry


theorem compiled_length (e : Expr ι) (f : ι→ℕ) (t : ℕ) : (e.compile f t).length≤3*e.nodes := by
  sorry


theorem compiled_targets (e : Expr ι) (f : ι→ℕ) (t : ℕ) (g : Gate) (h : g∈e.compile f t) :
    t≤g.target ∧ g.target<t+e.nodes := by
  sorry


theorem program_untouched (p : List Gate) (i : ℕ) (s : State) (h : ∀ g∈p, i≠g.target) : run p s i=s i := by
  sorry


theorem formula_untouched (e : Expr ι) (f : ι→ℕ) (t j : ℕ) (s : State)
    (outside : j<t ∨ t+e.nodes≤j) : run (e.compile f t) s j=s j := by
  sorry

end Circuit
end HYM072
