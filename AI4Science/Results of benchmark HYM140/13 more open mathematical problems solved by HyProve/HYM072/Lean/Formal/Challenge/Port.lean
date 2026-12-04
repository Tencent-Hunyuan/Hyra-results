import Formal.Port

namespace HYM072
open Matrix

theorem tuned_pin_diagonalization (M t : ℝ) :
    tunedPin M t *ᵥ ![1,t] = (-M*(1+t^2)) • ![1,t] ∧
    tunedPin M t *ᵥ ![-t,1] = (M*(1+t^2)) • ![-t,1] ∧
    (![1,t] : Fin 2 → ℝ) ⬝ᵥ ![-t,1] = 0 := by
  sorry


theorem field_multiplicities (k : ℕ) :
    (5/4 : ℚ)*(9*k)-(11/2)*(2*k) = k/4 ∧
    (5/4 : ℚ)*(13*k)-(11/2)*(3*k) = -k/4 := by
  sorry


theorem compressed_transverse (t : ℝ) (a b : Bool) :
    mediatorCompression false t a b = if a=b then
      ((transverseOffset t + transverseField t * spinSign a : ℝ) : ℂ) else -(transverse t : ℂ) := by
  sorry


theorem compressed_axial (t : ℝ) (a b : Bool) :
    mediatorCompression true t a b = if a=b then
      ((axialOffset t + axialField t * spinSign a : ℝ) : ℂ) else 0 := by
  sorry


theorem transverse_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ transverse x - transverse y ∧ transverse x - transverse y ≤ y-x := by
  sorry


theorem axial_range : axialField 0 = 5/4 ∧ axialField 10 = -2035/404 := by
  sorry


theorem axial_tunable (r : ℝ) (lo : -9/2 ≤ r) (hi : r ≤ 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 10, axialField t = r := by
  sorry

end HYM072
