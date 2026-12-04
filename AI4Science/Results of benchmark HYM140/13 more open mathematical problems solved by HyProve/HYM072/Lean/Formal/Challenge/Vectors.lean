import Formal.Vectors

namespace HYM072
open Matrix NormedSpace WithLp

theorem unique_minimum_with_first_one (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    let A := rawFibre L (bitValue p) (bitValue r)
    ∃! v : Fin 4 → ℝ, v 0 = 1 ∧ A *ᵥ v = realMinimum A • v := by
  sorry


theorem normalise_distance (x y : Mediator) (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖normalize x-y‖ ≤ 2*‖x-y‖ := by
  sorry


theorem fibre_unit_vector (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    let A := rawFibre L (bitValue p) (bitValue r)
    ∃ v : Mediator, ‖v‖ = 1 ∧ 0 < v 0 ∧ A *ᵥ ofLp v = realMinimum A • ofLp v ∧
      ‖v - basis00‖ ≤ 24/L := by
  sorry


theorem fibre_overlap_leakage (L : ℝ) (hL : 100 ≤ L) (x y : Mediator)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (dx : ‖x-basis00‖ ≤ 24/L) (dy : ‖y-basis00‖ ≤ 24/L) :
    0 ≤ 1-inner ℝ x y ∧ 1-inner ℝ x y ≤ 1152/L^2 ∧
      ‖(Submodule.span ℝ {y})ᗮ.starProjection x‖ ≤ 48/L := by
  sorry

end HYM072
