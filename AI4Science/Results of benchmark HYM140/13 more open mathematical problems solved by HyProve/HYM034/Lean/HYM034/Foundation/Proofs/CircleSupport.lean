module

public import HYM034.Foundation.Proofs.EllipseDifferential
public import HYM034.Foundation.Proofs.CurveTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem circle_chord_orientation (t h : ℝ) :
    areaForm (angularTangent (2*Real.pi) (circlePoint 1 t))
      (circlePoint 1 (t+h)-circlePoint 1 t) = 2*Real.pi*(1-Real.cos (2*Real.pi*h)) := by
  have hh := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  simp only [areaForm,angularTangent,circlePoint,Prod.fst_sub,Prod.snd_sub,one_mul,
    mul_add,Real.sin_add,Real.cos_add]
  linear_combination 2*Real.pi*(1-Real.cos (2*Real.pi*h))*hh

theorem circle_chord_orientation_lower (t : ℝ) {h : ℝ} (hh : |h| ≤ 1/2) :
    16*Real.pi*h^2 ≤ areaForm (angularTangent (2*Real.pi) (circlePoint 1 t))
      (circlePoint 1 (t+h)-circlePoint 1 t) := by
  rw [circle_chord_orientation]
  have hx : |Real.pi*h| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hb := Real.mul_abs_le_abs_sin hx
  have he : 2/Real.pi*|Real.pi*h| = 2*|h| := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    field_simp
  rw [he] at hb
  have hs : 4*h^2 ≤ Real.sin (Real.pi*h)^2 := by
    nlinarith [sq_abs h,sq_abs (Real.sin (Real.pi*h)),abs_nonneg h,
      abs_nonneg (Real.sin (Real.pi*h))]
  have hc := Real.cos_two_mul (Real.pi*h)
  have hid := Real.sin_sq_add_cos_sq (Real.pi*h)
  have hl : 8*h^2 ≤ 1-Real.cos (2*Real.pi*h) := by
    have he' : 2*(Real.pi*h) = 2*Real.pi*h := by ring
    rw [he'] at hc
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*Real.pi by positivity)]

end HYM034.Foundation.Construction
