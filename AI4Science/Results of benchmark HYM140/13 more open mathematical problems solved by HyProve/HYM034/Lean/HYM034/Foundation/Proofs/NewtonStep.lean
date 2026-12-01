module

public import HYM034.Foundation.Proofs.CurveLinearization
public import HYM034.Foundation.Proofs.ReducibilityBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Residual of the triangular linear equation in the moving frame. -/
def triangularResidual (e : Plane) (w : Plane) (S : ℝ) (u uShift : Plane) : Plane :=
  frameCoordinates w e + shearLinear S u - uShift

/-- The exact nonlinear correction identity. No Taylor term is discarded. -/
theorem newton_correction_identity (F : Plane → Plane) (L : Plane →L[ℝ] Plane)
    (x y v w u uShift : Plane) (S : ℝ) (hw : w ≠ 0) :
    F (x + tangentFrame v u) - (y + tangentFrame w uShift) =
      tangentFrame w ((reducedDerivative L v w - shearLinear S) u +
        triangularResidual (F x - y) w S u uShift) +
      mapTaylorRemainder F L x (tangentFrame v u) := by
  have hc : (reducedDerivative L v w - shearLinear S) u +
      triangularResidual (F x - y) w S u uShift =
        frameCoordinates w (L (tangentFrame v u) + (F x - y) - tangentFrame w uShift) := by
    simp only [triangularResidual, sub_apply, reducedDerivative,
      ContinuousLinearMap.comp_apply, map_add, map_sub, frameCoordinates_tangentFrame hw]
    abel
  rw [hc, tangentFrame_frameCoordinates hw]
  unfold mapTaylorRemainder
  abel

/-- Automatic reducibility controls the genuine new nonlinear error by a
bilinear term, the linear solver residual, and the retained Taylor remainder. -/
theorem newton_correction_bound (F : Plane → Plane) (L : Plane →L[ℝ] Plane)
    (x y v w u uShift : Plane)
    (hL : PreservesAreaForm L) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : ‖reducedError L v w‖ ≤ 1 / 2) :
    ‖F (x + tangentFrame v u) - (y + tangentFrame w uShift)‖ ≤
      ‖tangentFrame w‖ *
        ((3 + 2 * |reducedShear L v w|) * ‖reducedError L v w‖ * ‖u‖ +
          ‖triangularResidual (F x - y) w (reducedShear L v w) u uShift‖) +
      ‖mapTaylorRemainder F L x (tangentFrame v u)‖ := by
  rw [newton_correction_identity F L x y v w u uShift (reducedShear L v w) hw]
  have hb := automatic_reducibility_operator_bound hL hv hw he
  have hterm : ‖(reducedDerivative L v w - shearLinear (reducedShear L v w)) u‖ ≤
      (3 + 2 * |reducedShear L v w|) * ‖reducedError L v w‖ * ‖u‖ :=
    ((reducedDerivative L v w - shearLinear (reducedShear L v w)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  calc
    _ ≤ ‖tangentFrame w ((reducedDerivative L v w - shearLinear (reducedShear L v w)) u +
        triangularResidual (F x - y) w (reducedShear L v w) u uShift)‖ +
        ‖mapTaylorRemainder F L x (tangentFrame v u)‖ := norm_add_le _ _
    _ ≤ ‖tangentFrame w‖ *
        ‖(reducedDerivative L v w - shearLinear (reducedShear L v w)) u +
          triangularResidual (F x - y) w (reducedShear L v w) u uShift‖ +
        ‖mapTaylorRemainder F L x (tangentFrame v u)‖ :=
      add_le_add ((tangentFrame w).le_opNorm _) le_rfl
    _ ≤ ‖tangentFrame w‖ *
        (‖(reducedDerivative L v w - shearLinear (reducedShear L v w)) u‖ +
          ‖triangularResidual (F x - y) w (reducedShear L v w) u uShift‖) +
        ‖mapTaylorRemainder F L x (tangentFrame v u)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _)
        (norm_nonneg (tangentFrame w))) le_rfl
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hterm le_rfl) (norm_nonneg (tangentFrame w))) le_rfl

end HYM034.Foundation.Construction
