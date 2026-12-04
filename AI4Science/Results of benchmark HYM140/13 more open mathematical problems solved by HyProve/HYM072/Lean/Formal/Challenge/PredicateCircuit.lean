import Formal.PredicateCircuit

namespace HYM072
namespace Circuit

theorem disjoint_programs_commute (p q : List Gate)
    (sep : ∀ g∈p,∀ h∈q,∀ i,g.Uses i → ¬h.Uses i) (s : State) :
    run p (run q s)=run q (run p s) := by
  sorry


theorem predicate_activation (test body : List Gate) (f k : ℕ) (dist : f≠k)
    (valid : ∀ g∈test,g.Valid ∧ ¬g.Uses k)
    (closed : ∀ g∈body,g.Valid ∧ ¬g.Uses f ∧ ¬g.Uses k)
    (disjoint : ∀ g∈test,∀ h∈body,∀ i,g.Uses i → ¬h.Uses i)
    (s : State) (clean : s k=false) :
    let q := predicateProgram test body f k
    run q s=(if run test s f then run body s else s) ∧
    q.length≤2*test.length+3*body.length ∧ ∀ g∈q,g.Valid := by
  sorry

end Circuit
end HYM072
