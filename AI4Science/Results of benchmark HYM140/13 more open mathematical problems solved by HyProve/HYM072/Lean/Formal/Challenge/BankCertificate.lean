import Formal.BankCertificate

namespace HYM072
open Circuit
variable {n M R : ℕ} (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n)) (C I : CoinTable (2^R))

theorem full_selector_circuit (l : ℕ) :
    let w := n+(R+(l+1))
    let N := bankFormulaSize M R l
    let p := bankProgram es idle C I l
    physicalBank es idle C I l=multiplex (pairBank (S:=2^l) es idle C I) ∧
    p.length≤bankGateCount n M R l ∧ (∀ g∈p, g.Valid ∧ ∀ j, g.Uses j → j<2*w+N) ∧
      ∀ (q : BankConfig n R l) j, w≤j → run p (bankInitial q) j=false := by
  sorry

end HYM072
