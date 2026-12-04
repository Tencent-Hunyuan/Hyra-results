import Formal.BankProgram
namespace HYM072
open Circuit
def bankInitial (q : BankConfig n R l) (k : ℕ) : Bool :=
  if h : k<n+(R+(l+1)) then bankBits q ((bankNumbering n R l).symm ⟨k,h⟩) else false

def physicalBank (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n))
    (C I : CoinTable (2^R)) (l : ℕ) (q : BankConfig n R l) : BankConfig n R l :=
  decodeBank (fun j => run (bankProgram es idle C I l) (bankInitial q) (bankNumbering n R l j).val)
end HYM072
