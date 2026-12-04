import Formal.BankProgram

namespace HYM072
open Circuit
variable {n M R l : ℕ} (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n)) (C I : CoinTable (2^R))

theorem on_pair_involution {V : Type} [DecidableEq V] (e : WitnessPair V) (T : CoinTable (2^R)) :
    Function.Involutive (onPair e.first e.second e.distinct T.physicalGate) := by
  sorry


theorem bank_involution : Function.Involutive (multiplex (pairBank (S:=2^l) es idle C I)) := by
  sorry


theorem selector_formula_implements (q : BankConfig n R l) (j : BankWire n R l) :
    (bankFormula es idle C I l j).eval (bankBits q)=bankBits (multiplex (pairBank es idle C I) q) j := by
  sorry


theorem bank_formula_bound (j : BankWire n R l) :
    (bankFormula es idle C I l j).nodes≤bankFormulaSize M R l := by
  sorry

end HYM072
