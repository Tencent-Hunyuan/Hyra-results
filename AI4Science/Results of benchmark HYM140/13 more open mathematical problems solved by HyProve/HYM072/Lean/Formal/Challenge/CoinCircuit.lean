import Formal.CoinCircuit

namespace HYM072
namespace CoinTable
open Circuit
variable {R : ℕ} (T : CoinTable (2^R))

theorem partner_bit_formula (q : CoinConfig R) (i : ℕ) (hi : i<R+2) :
    (T.partnerBit i).eval (coinConfigBits q)=(registerRank (T.mate q.2)).getLsbD i := by
  sorry

end CoinTable
end HYM072
