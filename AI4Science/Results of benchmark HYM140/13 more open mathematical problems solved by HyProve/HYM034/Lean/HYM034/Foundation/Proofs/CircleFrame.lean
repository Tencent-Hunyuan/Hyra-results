module

public import HYM034.Foundation.Proofs.NormalFormShear
public import HYM034.Foundation.Proofs.FrameChangeBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem circlePoint_continuous (r : ℝ) : Continuous (circlePoint r) := by
  unfold circlePoint
  fun_prop

theorem circlePoint_periodic (r : ℝ) : Function.Periodic (circlePoint r) 1 := by
  intro x
  simp only [circlePoint, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem circlePoint_hasDerivAt (r x : ℝ) :
    HasDerivAt (circlePoint r) (angularTangent (2*Real.pi) (circlePoint r x)) x := by
  have h := (hasDerivAt_id x).const_mul (2*Real.pi)
  convert (h.cos.const_mul r).prodMk (h.sin.const_mul r) using 1 <;>
    ext <;> dsimp [circlePoint, angularTangent] <;> ring

theorem circlePoint_ne_zero {r : ℝ} (hr : r ≠ 0) (x : ℝ) : circlePoint r x ≠ 0 := by
  intro he
  have hh := radiusSq_circlePoint r x
  rw [he] at hh
  have hh' : r^2 = 0 := by simpa [radiusSq] using hh.symm
  exact (pow_ne_zero 2 hr) hh'

theorem circle_tangent_bound {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    ‖angularTangent (2*Real.pi) (circlePoint r x)‖ ≤ (2*Real.pi) * r := by
  change max ‖-(2*Real.pi)*(r*Real.sin (2*Real.pi*x))‖
    ‖(2*Real.pi)*(r*Real.cos (2*Real.pi*x))‖ ≤ _
  simp only [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hr,
    abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply max_le
  · nlinarith [Real.abs_sin_le_one (2*Real.pi*x), mul_nonneg (by positivity : 0 ≤ 2*Real.pi) hr]
  · nlinarith [Real.abs_cos_le_one (2*Real.pi*x), mul_nonneg (by positivity : 0 ≤ 2*Real.pi) hr]

theorem circle_normal_bound {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ‖normalCompanion (angularTangent (2*Real.pi) (circlePoint r x))‖ ≤ 1/((2*Real.pi)*r) := by
  rw [normalCompanion_norm_formula
    (angularTangent_ne_zero (by positivity) (circlePoint_ne_zero hr.ne' x)),
    tangentSquare_angularTangent, radiusSq_circlePoint]
  calc
    _ ≤ ((2*Real.pi)*r) / ((2*Real.pi)^2*r^2) :=
      div_le_div_of_nonneg_right (circle_tangent_bound hr.le x) (by positivity)
    _ = _ := by field_simp

theorem rotationNormalForm_circle_tangent (p : Polynomial ℝ) (r x ξ : ℝ)
    (hξ : actionFrequency p (r^2/2) = 2*Real.pi*ξ) :
    (fderiv ℝ (rotationNormalForm (polynomialAngle p)) (circlePoint r x))
      (angularTangent (2*Real.pi) (circlePoint r x)) =
        angularTangent (2*Real.pi) (circlePoint r (x+ξ)) := by
  have hd := ((analyticAt_rotationNormalForm (analyticAt_polynomialAngle p)
    (circlePoint r x)).differentiableAt.hasFDerivAt).comp_hasDerivAt x (circlePoint_hasDerivAt r x)
  have he : (fun t => rotationNormalForm (polynomialAngle p) (circlePoint r t)) =
      fun t => circlePoint r (t+ξ) := funext (fun t => rotationNormalForm_circlePoint p r t ξ hξ)
  simp only [Function.comp_def] at hd
  rw [he] at hd
  have hi : HasDerivAt (fun t : ℝ => t+ξ) 1 x := (hasDerivAt_id x).add_const ξ
  have hd₂ : HasDerivAt (fun t => circlePoint r (t+ξ))
      (angularTangent (2*Real.pi) (circlePoint r (x+ξ))) x := by
    simpa only [Function.comp_def, one_smul] using
      (circlePoint_hasDerivAt r (x+ξ)).scomp x hi
  exact hd.unique hd₂

end HYM034.Foundation.Construction
