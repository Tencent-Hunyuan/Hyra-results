import Formal.FibreApprox

namespace HYM072
open Matrix

theorem chain_residual_identity (L : ℝ) (hL : L ≠ 0) (p r : Bool) (i : Fin 4) :
    ((rawFibre L (bitValue p) (bitValue r)) *ᵥ trial L⁻¹ p r) i -
      chainTarget L (bitValue p) (bitValue r) * trial L⁻¹ p r i =
      (L⁻¹)^4 * horner L⁻¹ (residualCoeffs p r i) := by
  sorry


theorem chain_residual_bound (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (i : Fin 4) :
    |((rawFibre L (bitValue p) (bitValue r)) *ᵥ trial L⁻¹ p r) i -
      chainTarget L (bitValue p) (bitValue r) * trial L⁻¹ p r i| ≤ 10000/L^4 := by
  sorry


theorem trial_tail_bound (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (i : Fin 4) (hi : i ≠ 0) :
    |trial L⁻¹ p r i| ≤ 2/L := by
  sorry

end HYM072
