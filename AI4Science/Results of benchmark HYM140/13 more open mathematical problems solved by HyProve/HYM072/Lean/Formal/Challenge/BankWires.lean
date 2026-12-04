import Formal.BankWires

namespace HYM072
open Circuit

theorem relabel_formula (e : Expr ι) (f : ι→κ) (s : κ→Bool) : (e.relabel f).eval s=e.eval (s ∘ f) ∧
    (e.relabel f).nodes=e.nodes := by
  sorry


theorem bank_representation (f : BankWire n R l→Bool) (q : BankConfig n R l) :
    bankBits (decodeBank f)=f ∧ decodeBank (bankBits q)=q := by
  sorry


theorem local_layout (e : WitnessPair (Fin n)) (q : BankConfig n R l) :
    bankBits q ∘ localWire e R l=coinConfigBits (localConfig e q) := by
  sorry


theorem branch_formula_correct (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) (q : BankConfig n R l) (j : BankWire n R l) :
    (branchWire e T j).eval (bankBits q)=bankBits (branchAction e T q) j := by
  sorry

end HYM072
