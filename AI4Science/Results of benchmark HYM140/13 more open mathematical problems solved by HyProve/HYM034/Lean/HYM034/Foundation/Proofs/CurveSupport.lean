module

public import HYM034.Foundation.Proofs.CircleSupport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- A small C2 perturbation of the unit circle stays on the correct side of
its tangent line. The quadratic estimate includes arbitrarily close points. -/
theorem unit_circle_support_bound {f : ℝ → Plane}
    (hf : ContDiff ℝ ∞ f)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (h₂ : ∀ x, ‖iteratedDeriv 2 (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (t h : ℝ) (hh : |h| ≤ 1/2) :
    h^2 ≤ areaForm (deriv f t) (f (t+h)-f t) := by
  let c : ℝ → Plane := circlePoint 1
  let e : ℝ → Plane := fun x => f x-c x
  have hc : ContDiff ℝ ∞ c := by
    change ContDiff ℝ ∞ (fun t : ℝ => (1*Real.cos (2*Real.pi*t), 1*Real.sin (2*Real.pi*t)))
    fun_prop
  have he : ContDiff ℝ ∞ e := hf.sub hc
  have hc' : deriv c t = angularTangent (2*Real.pi) (circlePoint 1 t) :=
    (circlePoint_hasDerivAt 1 t).deriv
  have hc₂ (x : ℝ) : ‖iteratedDeriv 2 c x‖ ≤ (2*Real.pi)^2 := by
    have hh := ellipse_second_bound (ContinuousLinearMap.id ℝ Plane) (by norm_num : (0:ℝ)≤1) x
    simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,mul_one,one_mul] using hh
  have hv : ‖deriv c t‖ ≤ 2*Real.pi := by
    rw [hc']; simpa only [mul_one] using circle_tangent_bound (by norm_num : (0:ℝ)≤1) t
  have he' : deriv e t = deriv f t-deriv c t :=
    (hf.differentiable (by simp) t).hasDerivAt.sub
      (hc.differentiable (by simp) t).hasDerivAt |>.deriv
  have hdf : deriv f t = deriv c t+deriv e t := by rw [he']; abel
  let R := c (t+h)-c t-h • deriv c t
  let E := e (t+h)-e t-h • deriv e t
  have hR : ‖R‖ ≤ (2*Real.pi)^2*h^2 := by
    have hb := curve_taylor_remainder_bound hc (sq_nonneg (2*Real.pi)) hc₂ t (t+h)
    simpa only [add_sub_cancel_left,sq_abs] using hb
  have hE : ‖E‖ ≤ (1/100)*h^2 := by
    have hb := curve_taylor_remainder_bound he (by norm_num : (0:ℝ)≤1/100) h₂ t (t+h)
    simpa only [add_sub_cancel_left,sq_abs] using hb
  have hve : ‖deriv e t‖ ≤ 1/100 := h₁ t
  have hvf : ‖deriv f t‖ ≤ 2*Real.pi+1/100 := by
    rw [hdf]; exact (norm_add_le _ _).trans (add_le_add hv hve)
  have hi : areaForm (deriv f t) (f (t+h)-f t) -
      areaForm (deriv c t) (c (t+h)-c t) =
      areaForm (deriv e t) R+areaForm (deriv f t) E := by
    rw [hdf]
    dsimp [R,E,e,areaForm]
    rw [show deriv (fun x => f x-c x) t = deriv f t-deriv c t from he']
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring
  have hb : |areaForm (deriv f t) (f (t+h)-f t) -
      areaForm (deriv c t) (c (t+h)-c t)| ≤ 2*h^2 := by
    rw [hi]
    calc
      _ ≤ |areaForm (deriv e t) R|+|areaForm (deriv f t) E| := abs_add_le _ _
      _ ≤ 2*‖deriv e t‖*‖R‖+2*‖deriv f t‖*‖E‖ :=
        add_le_add (areaForm_norm_bound _ _) (areaForm_norm_bound _ _)
      _ ≤ 2*(1/100)*((2*Real.pi)^2*h^2)+2*(2*Real.pi+1/100)*((1/100)*h^2) := by gcongr
      _ ≤ 2*h^2 := by
        have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_le_four,Real.pi_pos]
        have hcoef : 2*(1/100)*(2*Real.pi)^2+2*(2*Real.pi+1/100)*(1/100) ≤ (2:ℝ) := by
          nlinarith [Real.pi_le_four]
        nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg h)]
  have hlo : 16*Real.pi*h^2 ≤ areaForm (deriv c t) (c (t+h)-c t) := by
    rw [hc']; exact circle_chord_orientation_lower t hh
  have hpi : 3 ≤ 16*Real.pi := by linarith [Real.pi_gt_three]
  have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg h)
  have hb' := (abs_le.mp hb).1
  linarith

end HYM034.Foundation.Construction
