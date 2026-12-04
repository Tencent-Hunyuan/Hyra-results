import Formal.ComplexFibre

namespace HYM072
open Matrix WithLp

theorem complex_vector_norm (v : Mediator) : ‖complexVector v‖ = ‖v‖ := by
  sorry


theorem physical_fibre_gap (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (E : ℝ)
    (w : Fin 4 → ℂ) (hw : w ≠ 0) (h : fibreMatrix L p r *ᵥ w = (E:ℂ) • w)
    (hne : E ≠ matrixGround (fibreMatrix L p r)) :
    matrixGround (fibreMatrix L p r)+L ≤ E := by
  sorry


theorem physical_ground_phase_unique (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    ∃! w : CMediator, ‖w‖ = 1 ∧ positiveFirst w ∧
      fibreMatrix L p r *ᵥ ofLp w = (matrixGround (fibreMatrix L p r):ℂ) • ofLp w := by
  sorry


theorem physical_ground_line (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (v : Mediator)
    (h₀ : 0 < v 0)
    (hv : rawFibre L (bitValue p) (bitValue r) *ᵥ ofLp v =
      realMinimum (rawFibre L (bitValue p) (bitValue r)) • ofLp v)
    (w : Fin 4 → ℂ) (hw : fibreMatrix L p r *ᵥ w = (matrixGround (fibreMatrix L p r):ℂ) • w) :
    w = (w 0 / (v 0 : ℂ)) • ofLp (complexVector v) := by
  sorry


theorem physical_fibre_hermitian (L : ℝ) (p r : Bool) : (fibreMatrix L p r).IsHermitian := by
  sorry


theorem physical_real_ground (L : ℝ) (p r : Bool) (v : Mediator)
    (hv : rawFibre L (bitValue p) (bitValue r) *ᵥ ofLp v =
      realMinimum (rawFibre L (bitValue p) (bitValue r)) • ofLp v) :
    fibreMatrix L p r *ᵥ ofLp (complexVector v) =
      (matrixGround (fibreMatrix L p r):ℂ) • ofLp (complexVector v) := by
  sorry

end HYM072
