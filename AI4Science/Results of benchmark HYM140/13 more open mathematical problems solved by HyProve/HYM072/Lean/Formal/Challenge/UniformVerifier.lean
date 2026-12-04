import Formal.UniformVerifier

namespace HYM072
open Circuit Polynomial

theorem mapped_verifier_instructions (B : ℕ) (v : VerifierCode) (fit : v.Fits B) :
    ∀ g∈verifierInstructions B v, g.Valid ∧ g.width≤3*B+1 := by
  sorry


theorem uniform_verifier_action (B : ℕ) (v : VerifierCode) (fit : v.Fits B)
    (q : BankConfig v.witnesses v.coins v.selectors) (s : State)
    (input : ∀ i,i<B → s (verifierWire B v i)=bankInitial q i) :
    universalVerifierAction B v s=v.action q := by
  sorry


theorem uniform_verifier_resources (B : ℕ) :
    let W := 3*B+1
    (universalVerifierProgram B).length≤3*B*(W+W^2+W^3) ∧
    ∀ g∈universalVerifierProgram B,g.Valid ∧ g.width≤W+1+B*(W+W^2+W^3) := by
  sorry

end HYM072
