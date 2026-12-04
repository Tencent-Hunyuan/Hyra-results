import Formal.TransversePin

namespace HYM072
open Matrix
open scoped ComplexOrder

theorem transverse_eigenvectors :
    ancillaA *ᵥ ancillaGround = (-5/4:ℂ) • ancillaGround ∧
    ancillaA *ᵥ ancillaExcited = (5/4:ℂ) • ancillaExcited ∧
    star ancillaGround ⬝ᵥ ancillaExcited = 0 ∧
    star ancillaGround ⬝ᵥ (ancillaZ *ᵥ ancillaGround) = (-3/5:ℂ)*(star ancillaGround ⬝ᵥ ancillaGround) := by
  sorry


theorem common_pin_budget (m : ℕ) (B ε v : ℚ) (hm : 0<m) (he : 0<ε)
    (hv : 0 ≤ v) (hb : v ≤ B) :
    (4/5)^2*v^2/(ε/m)+(6/5)*v ≤ 2*(5/4)*(commonPinWeight m B ε : ℚ) := by
  sorry


theorem transverse_pin_lower (W v ε : ℝ) (he : 0<ε) (hv : 0 ≤ v)
    (hW : (4/5)^2*v^2/ε+(6/5)*v ≤ 2*(5/4)*W) (z : Bool) :
    (cancelField z W v + ε • 1).PosSemidef := by
  sorry


theorem transverse_pin_compression (z : Bool) (W v : ℝ) :
    star ancillaGround ⬝ᵥ (cancelField z W v *ᵥ ancillaGround) = 0 := by
  sorry

end HYM072
