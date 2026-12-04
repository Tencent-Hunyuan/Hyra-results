import Formal.CoinCircuitSize

namespace HYM072
namespace CoinTable
open Circuit
variable {R : ℕ} (T : CoinTable (2^R))

theorem partner_formula_size (j : ℕ) : (T.partnerBit j).nodes≤partnerFormulaBound R := by
  sorry


theorem reversible_formula_size (j : Fin (R+3)) : (T.gateBit j).nodes≤gateFormulaBound R := by
  sorry

end CoinTable
end HYM072
