import Formal.Longitudinal

namespace HYM072
open Matrix
open scoped Kronecker

theorem longitudinal_conjugation {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :
    reindex (flipAll n) (flipAll n) (timEven J t + timLongitudinal g) =
      timEven J t - timLongitudinal g := by
  sorry


theorem anchored_TIM_blocks {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :
    anchoredTIM J t g = sectors (fun z : Bool => if z then timEven J t - timLongitudinal g
      else timEven J t + timLongitudinal g) := by
  sorry


theorem eliminate_longitudinal_fields {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :
    matrixGround (anchoredTIM J t g) = matrixGround (timEven J t + timLongitudinal g) := by
  sorry

end HYM072
