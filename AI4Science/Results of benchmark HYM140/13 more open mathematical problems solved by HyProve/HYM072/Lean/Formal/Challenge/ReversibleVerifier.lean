import Formal.ReversibleVerifier

namespace HYM072
namespace CoinTable
open Circuit
variable {R : ℕ} (T : CoinTable (2^R))

theorem bit_circuit_implements_gate (q : CoinConfig R) :
    expressed T.gateBit (coinConfigBits q)=coinConfigBits (T.gate q) := by
  sorry


theorem compiled_gate_action (q : CoinConfig R) :
    T.physicalGate q=T.gate q ∧
    (∀ j, R+3≤j → run T.reversibleProgram (initialWires q) j=false) := by
  sorry


theorem two_qubit_reversible_verifier :
    T.reversibleProgram.length≤coinVerifierGateBound R ∧
    (∀ g∈T.reversibleProgram, g.Valid ∧ ∀ j, g.Uses j → j<2*(R+3)+gateFormulaBound R) ∧
    (∀ (q : CoinConfig R) (j : ℕ), R+3≤j → run T.reversibleProgram (initialWires q) j=false) ∧
    ∀ a b, acceptanceEntry T.physicalGate a b=((if a=b then 1 else 0)+(T.count a b:ℚ)/2^R)/2 := by
  sorry

end CoinTable
end HYM072
