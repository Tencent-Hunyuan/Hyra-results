module

public import HYM034.Foundation.Proofs.ChartDefect
public import HYM034.Foundation.Proofs.CircleFrame
public import HYM034.Foundation.Proofs.FrameErrorScaled
public import HYM034.Foundation.Proofs.FrameContinuity
public import HYM034.Foundation.Proofs.ShearMeanTransfer
public import HYM034.Foundation.Proofs.NormalShearBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def chartCircleTangent (χ : Plane → Plane) (r x : ℝ) : Plane :=
  fderiv ℝ χ (circlePoint r x) (angularTangent (2*Real.pi) (circlePoint r x))

def chartCircleShear (χ : Plane → Plane) (r ξ x : ℝ) : ℝ :=
  reducedShear (fderiv ℝ localT (χ (circlePoint r x)))
    (chartCircleTangent χ r x) (chartCircleTangent χ r (x+ξ))

def chartCircleCoefficient (χ : Plane → Plane) (r x : ℝ) : ℝ :=
  frameChangeCoefficient (fderiv ℝ χ (circlePoint r x))
    (angularTangent (2*Real.pi) (circlePoint r x))

def chartCircleError (p : Polynomial ℝ) (χ : Plane → Plane) (r ξ x : ℝ) : ℝ :=
  (frameCoordinates (chartCircleTangent χ r (x+ξ))
    (fderiv ℝ (chartDefect p χ) (circlePoint r x)
      (normalCompanion (angularTangent (2*Real.pi) (circlePoint r x)) -
        chartCircleCoefficient χ r x • angularTangent (2*Real.pi) (circlePoint r x)))).1

theorem chartCircleTangent_hasDerivAt {χ : Plane → Plane} {r x : ℝ}
    (hχ : DifferentiableAt ℝ χ (circlePoint r x)) :
    HasDerivAt (fun t => χ (circlePoint r t)) (chartCircleTangent χ r x) x :=
  hχ.hasFDerivAt.comp_hasDerivAt x (circlePoint_hasDerivAt r x)

theorem chartCircleShear_identity {p : Polynomial ℝ} {χ : Plane → Plane} {r ξ x : ℝ}
    (hr : r ≠ 0) (hξ : actionFrequency p (r^2/2) = 2*Real.pi*ξ)
    (hA : PreservesFormAt areaForm χ (circlePoint r x))
    (hB : PreservesFormAt areaForm χ (circlePoint r (x+ξ)))
    (hT : DifferentiableAt ℝ localT (χ (circlePoint r x))) :
    chartCircleShear χ r ξ x = normalCircleShear p r +
      chartCircleCoefficient χ r (x+ξ) - chartCircleCoefficient χ r x +
      chartCircleError p χ r ξ x := by
  have hN := rotationNormalForm_preserves_area
    (fun t => (analyticAt_polynomialAngle p t).differentiableAt) (circlePoint r x)
  have hv := angularTangent_ne_zero (by positivity : (2*Real.pi:ℝ) ≠ 0) (circlePoint_ne_zero hr x)
  have hw := angularTangent_ne_zero (by positivity : (2*Real.pi:ℝ) ≠ 0) (circlePoint_ne_zero hr (x+ξ))
  have he : ∀ z, fderiv ℝ localT (χ (circlePoint r x)) (fderiv ℝ χ (circlePoint r x) z) =
      fderiv ℝ χ (circlePoint r (x+ξ))
        (fderiv ℝ (rotationNormalForm (polynomialAngle p)) (circlePoint r x) z) +
      fderiv ℝ (chartDefect p χ) (circlePoint r x) z := by
    have hB' : DifferentiableAt ℝ χ (rotationNormalForm (polynomialAngle p) (circlePoint r x)) := by
      rw [rotationNormalForm_circlePoint p r x ξ hξ]
      exact hB.1
    simpa only [rotationNormalForm_circlePoint p r x ξ hξ] using chartDefect_chain hA.1 hB' hT
  have h := reducedShear_change_coordinates hA.2 hB.2 hN.2 hv hw
    (rotationNormalForm_circle_tangent p r x ξ hξ) he
  have hS := normal_form_circle_shear p hr x
  rw [rotationNormalForm_circlePoint p r x ξ hξ] at hS
  rw [hS] at h
  exact h

theorem chartCircleCoefficient_periodic (χ : Plane → Plane) (r : ℝ) :
    Function.Periodic (chartCircleCoefficient χ r) 1 := by
  intro x
  simp only [chartCircleCoefficient, circlePoint_periodic r x]

end HYM034.Foundation.Construction
