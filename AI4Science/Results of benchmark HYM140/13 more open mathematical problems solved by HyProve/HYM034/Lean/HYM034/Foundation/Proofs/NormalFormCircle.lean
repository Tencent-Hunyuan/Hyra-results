module

public import HYM034.Foundation.Proofs.PowerSeriesCircle
public import HYM034.Foundation.Proofs.ActionFrequency

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem radiusSq_circlePoint (r x : ℝ) : radiusSq (circlePoint r x) = r ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  dsimp [radiusSq, circlePoint]
  nlinarith [sq_nonneg r]

theorem radialTwist_circlePoint (θ : ℝ → ℝ) (r x : ℝ) :
    radialTwist θ (circlePoint r x) = circlePoint r (x + θ (r ^ 2) / (2 * Real.pi)) := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  have he : 2 * Real.pi * (x + θ (r ^ 2) / (2 * Real.pi)) = 2 * Real.pi * x + θ (r ^ 2) := by
    field_simp
  rw [radialTwist, radiusSq_circlePoint]
  simp only [circlePoint, he, Real.cos_add, Real.sin_add]
  ext <;> dsimp <;> ring

theorem ellipticRotation_circlePoint (r x : ℝ) :
    ellipticRotation (circlePoint r x) = circlePoint r (x + rotationNumber) := by
  have hm : multiplier = Complex.exp ((2 * Real.pi * rotationNumber : ℝ) * Complex.I) := exp_rotationNumber.symm
  change planeRotationL multiplier (circlePoint r x) = _
  rw [planeRotationL_apply, hm]
  simp only [circlePoint]
  have he : 2 * Real.pi * (x + rotationNumber) = 2 * Real.pi * x + 2 * Real.pi * rotationNumber := by ring
  rw [he]
  simp [Complex.exp_re, Complex.exp_im, Real.cos_add, Real.sin_add]
  constructor <;> ring

theorem rotationNormalForm_circlePoint (p : Polynomial ℝ) (r x ξ : ℝ)
    (hξ : actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ) :
    rotationNormalForm (polynomialAngle p) (circlePoint r x) = circlePoint r (x + ξ) := by
  rw [rotationNormalForm, radialTwist_circlePoint, ellipticRotation_circlePoint]
  congr 1
  dsimp [actionFrequency] at hξ
  have hp : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
  have harg : polynomialAngle p (r ^ 2) + multiplier.arg = 2 * Real.pi * ξ := by
    have he : 2 * (r ^ 2 / 2) = r ^ 2 := by ring
    rw [he] at hξ
    linarith
  dsimp [rotationNumber]
  rw [add_assoc, ← add_div, harg]
  simp [hp]

end HYM034.Foundation.Construction
