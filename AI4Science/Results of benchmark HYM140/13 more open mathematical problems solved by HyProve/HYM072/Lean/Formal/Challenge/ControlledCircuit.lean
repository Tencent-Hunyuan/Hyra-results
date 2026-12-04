import Formal.ControlledCircuit

namespace HYM072
namespace Circuit

theorem controlled_gate (g : Gate) (f k : ℕ) (dist : f≠k) (v : g.Valid) (hf : ¬g.Uses f) (hk : ¬g.Uses k)
    (s : State) (clean : s k=false) : run (g.control f k) s=(if s f then g.act s else s) ∧
    (∀ h∈g.control f k, h.Valid) ∧ (g.control f k).length≤3 := by
  sorry


theorem controlled_program (p : List Gate) (f k : ℕ) (dist : f≠k)
    (closed : ∀g∈p, g.Valid ∧ ¬g.Uses f ∧ ¬g.Uses k) (s : State) (clean : s k=false) :
    run (controlled f k p) s=(if s f then run p s else s) ∧
    (∀ g∈controlled f k p, g.Valid) ∧ (controlled f k p).length≤3*p.length := by
  sorry

end Circuit
end HYM072
