module

public import HYM034.Foundation.Proofs.CircleFrame
public import HYM034.Foundation.Proofs.EigenCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

def circleAcceleration (r t : ℝ) : Plane := (-(2*Real.pi)^2) • circlePoint r t

theorem circleVelocity_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun x => angularTangent (2*Real.pi) (circlePoint r x))
      (circleAcceleration r t) t := by
  have hh := (hasDerivAt_id t).const_mul (2*Real.pi)
  convert ((hh.sin.const_mul r).const_mul (-(2*Real.pi))).prodMk
    ((hh.cos.const_mul r).const_mul (2*Real.pi)) using 1 <;>
    ext <;> dsimp [circleAcceleration,circlePoint,angularTangent] <;> ring

theorem ellipse_first_derivative (L : Plane →L[ℝ] Plane) (r t : ℝ) :
    deriv (fun x => L (circlePoint r x)) t =
      L (angularTangent (2*Real.pi) (circlePoint r t)) :=
  (L.hasFDerivAt.comp_hasDerivAt t (circlePoint_hasDerivAt r t)).deriv

theorem ellipse_second_derivative (L : Plane →L[ℝ] Plane) (r t : ℝ) :
    iteratedDeriv 2 (fun x => L (circlePoint r x)) t = L (circleAcceleration r t) := by
  rw [show 2 = 1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  have he := funext (ellipse_first_derivative L r)
  rw [he]
  exact (L.hasFDerivAt.comp_hasDerivAt t (circleVelocity_hasDerivAt r t)).deriv

theorem circle_signed_curvature_numerator (r t : ℝ) :
    areaForm (angularTangent (2*Real.pi) (circlePoint r t)) (circleAcceleration r t) =
      (2*Real.pi)^3*r^2 := by
  have h := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  dsimp [areaForm,angularTangent,circlePoint,circleAcceleration]
  linear_combination (2*Real.pi)^3*r^2*h

theorem ellipse_signed_curvature_numerator {L : Plane →L[ℝ] Plane}
    (hL : PreservesAreaForm L) (r t : ℝ) :
    areaForm (deriv (fun x => L (circlePoint r x)) t)
      (iteratedDeriv 2 (fun x => L (circlePoint r x)) t) = (2*Real.pi)^3*r^2 := by
  rw [ellipse_first_derivative,ellipse_second_derivative,hL]
  exact circle_signed_curvature_numerator r t

theorem ellipse_first_bound (L : Plane →L[ℝ] Plane) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖deriv (fun x => L (circlePoint r x)) t‖ ≤ (‖L‖*(2*Real.pi))*r := by
  rw [ellipse_first_derivative]
  exact (L.le_opNorm _).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (circle_tangent_bound hr t) (norm_nonneg L))

theorem ellipse_second_bound (L : Plane →L[ℝ] Plane) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖iteratedDeriv 2 (fun x => L (circlePoint r x)) t‖ ≤ (‖L‖*(2*Real.pi)^2)*r := by
  rw [ellipse_second_derivative]
  have hb := norm_circlePoint_le r t
  rw [abs_of_nonneg hr] at hb
  have hc : ‖circleAcceleration r t‖ ≤ (2*Real.pi)^2*r := by
    dsimp [circleAcceleration]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  exact (L.le_opNorm _).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc (norm_nonneg L))

theorem areaForm_perturbation_bound (v w e f : Plane) :
    |areaForm (v+e) (w+f)-areaForm v w| ≤
      2*‖v‖*‖f‖+2*‖e‖*‖w‖+2*‖e‖*‖f‖ := by
  have he : areaForm (v+e) (w+f)-areaForm v w =
      areaForm v f+areaForm e w+areaForm e f := by dsimp [areaForm]; ring
  rw [he]
  calc
    _ ≤ |areaForm v f+areaForm e w|+|areaForm e f| := abs_add_le _ _
    _ ≤ (|areaForm v f|+|areaForm e w|)+|areaForm e f| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (areaForm_norm_bound v f) (areaForm_norm_bound e w))
      (areaForm_norm_bound e f)

end HYM034.Foundation.Construction
