import Formal.Pin

namespace HYM072
open Matrix
open scoped ComplexOrder

theorem palette_is_fixed : palette (3/4) (9/2) (-11/2) = fixedInteraction := by
  sorry


theorem palette_hermitian (r s f : ℝ) : (palette r s f).IsHermitian := by
  sorry


theorem fixed_stoquastic (i j : Bool × Bool) (h : i ≠ j) :
    (fixedInteraction i j).im = 0 ∧ (fixedInteraction i j).re ≤ 0 := by
  sorry


theorem pin_gap_positive (r s f : ℝ) (hf : f < 0) (hsep : 5/4 < r-s-f) :
    0 < pinGap r s f := by
  sorry


theorem pin_psd (r s f : ℝ) :
    (palette r s f - (s+f) • (1 : Interaction) -
      pinGap r s f • (1-pinProjector)).PosSemidef := by
  sorry


theorem pin_local_ground (r s f : ℝ) :
    palette r s f *ᵥ (Pi.single (false,true) 1) =
      ((s+f : ℝ) : ℂ) • (Pi.single (false,true) 1) := by
  sorry

end HYM072
