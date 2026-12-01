module

public import HYM034.Foundation.Proofs.RadialShear
public import HYM034.Foundation.Proofs.NormalFormCircle

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem planeRotationL_angularTangent (w : ℂ) (q : ℝ) (z : Plane) :
    planeRotationL w (angularTangent q z) = angularTangent q (planeRotationL w z) := by
  ext <;> simp [planeRotationL_apply, angularTangent] <;> ring

theorem planeRotationL_normalCompanion (w : ℂ) (hw : w * star w = 1) (z : Plane) :
    planeRotationL w (normalCompanion z) = normalCompanion (planeRotationL w z) := by
  have hsq : tangentSquare (planeRotationL w z) = tangentSquare z := radiusSq_rotation w hw z
  simp only [normalCompanion]
  rw [hsq]
  simp only [planeRotationL_apply]
  ext <;> simp <;> ring

theorem rotationNormalForm_ne_zero (θ : ℝ → ℝ) {z : Plane} (hz : z ≠ 0) :
    rotationNormalForm θ z ≠ 0 := by
  intro he
  apply radialTwist_ne_zero θ hz
  apply ellipticRotation.injective
  rw [map_zero]
  exact he

theorem rotationNormalForm_normal_image {θ : ℝ → ℝ} {d q : ℝ} {z : Plane}
    (hθ : HasDerivAt θ d (radiusSq z)) (hq : q ≠ 0) (hz : z ≠ 0) :
    (fderiv ℝ (rotationNormalForm θ) z) (normalCompanion (angularTangent q z)) =
      (-2*d/q^2) • angularTangent q (rotationNormalForm θ z) +
        normalCompanion (angularTangent q (rotationNormalForm θ z)) := by
  have hd := ellipticRotation.hasFDerivAt.comp z (hasFDerivAt_radialTwist hθ)
  change (fderiv ℝ (ellipticRotation ∘ radialTwist θ) z) _ = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, dRadialTwist_normalCompanion θ d hq hz]
  rw [map_add, map_smul]
  change (-2*d/q^2) • planeRotationL multiplier (angularTangent q (radialTwist θ z)) +
    planeRotationL multiplier (normalCompanion (angularTangent q (radialTwist θ z))) = _
  rw [planeRotationL_normalCompanion multiplier multiplier_mul_star,
    planeRotationL_angularTangent]
  rfl

theorem rotationNormalForm_reducedShear {θ : ℝ → ℝ} {d q : ℝ} {z : Plane}
    (hθ : HasDerivAt θ d (radiusSq z)) (hq : q ≠ 0) (hz : z ≠ 0) :
    reducedShear (fderiv ℝ (rotationNormalForm θ) z) (angularTangent q z)
      (angularTangent q (rotationNormalForm θ z)) = -2*d/q^2 :=
  reducedShear_of_normal_image (angularTangent_ne_zero hq (rotationNormalForm_ne_zero θ hz))
    (rotationNormalForm_normal_image hθ hq hz)

/-- The reduced shear on a circular normal-form orbit is constant in the
circle parameter. Its value is the actual derivative of the normal-form
angle, with the normalization for a one-period parameter. -/
theorem normal_form_circle_shear (p : Polynomial ℝ) {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    reducedShear (fderiv ℝ (rotationNormalForm (polynomialAngle p)) (circlePoint r x))
      (angularTangent (2*Real.pi) (circlePoint r x))
      (angularTangent (2*Real.pi) (rotationNormalForm (polynomialAngle p) (circlePoint r x))) =
        -deriv (polynomialAngle p) (r^2) / (2*Real.pi^2) := by
  have hz : circlePoint r x ≠ 0 := by
    intro he
    have hh := radiusSq_circlePoint r x
    rw [he] at hh
    have hh' : r^2 = 0 := by simpa [radiusSq] using hh.symm
    exact (pow_ne_zero 2 hr) hh'
  have hd := (analyticAt_polynomialAngle p (radiusSq (circlePoint r x))).differentiableAt.hasDerivAt
  rw [rotationNormalForm_reducedShear hd (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz,
    radiusSq_circlePoint]
  ring

end HYM034.Foundation.Construction
