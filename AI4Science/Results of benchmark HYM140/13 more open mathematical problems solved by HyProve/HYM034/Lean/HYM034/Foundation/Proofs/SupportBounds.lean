module

public import HYM034.Foundation.Proofs.SupportRegion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

theorem near_circle_deriv_bound {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100) (t : ℝ) :
    ‖deriv f t‖ ≤ 9 := by
  have hdiff : deriv (fun s => f s-circlePoint 1 s) t =
      deriv f t-angularTangent (2*Real.pi) (circlePoint 1 t) := by
    simpa only [Pi.sub_apply] using! ((hf.differentiable (by simp) t).hasDerivAt.sub
      (circlePoint_hasDerivAt 1 t)).deriv
  have hh := h₁ t
  rw [hdiff] at hh
  have hcircle := circle_tangent_bound (by norm_num : (0:ℝ)≤1) t
  have htri := norm_le_norm_sub_add (deriv f t) (angularTangent (2*Real.pi) (circlePoint 1 t))
  simp only [mul_one] at hcircle
  linarith [Real.pi_le_four]

theorem near_circle_tangent_margin {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x, ‖f x-circlePoint 1 x‖ ≤ 1/100)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (t : ℝ) (x : Plane) :
    |areaForm (deriv f t) (x-f t)-
      areaForm (angularTangent (2*Real.pi) (circlePoint 1 t)) (x-circlePoint 1 t)|
        ≤ ‖x‖/10+1 := by
  let c := circlePoint 1 t
  let v := angularTangent (2*Real.pi) c
  have hdiff : deriv (fun s => f s-circlePoint 1 s) t =
      deriv f t-angularTangent (2*Real.pi) (circlePoint 1 t) := by
    simpa only [Pi.sub_apply] using! ((hf.differentiable (by simp) t).hasDerivAt.sub
      (circlePoint_hasDerivAt 1 t)).deriv
  have hh := h₁ t
  rw [hdiff] at hh
  have hc : ‖c‖ ≤ 1 := by simpa using norm_circlePoint_le 1 t
  have hfc : ‖f t‖ ≤ 1+1/100 := by
    have htri := norm_le_norm_sub_add (f t) c
    linarith [h₀ t]
  have hv : ‖v‖ ≤ 2*Real.pi := by
    simpa only [mul_one] using circle_tangent_bound (by norm_num : (0:ℝ)≤1) t
  have hcf : ‖c-f t‖ ≤ 1/100 := by rw [norm_sub_rev]; exact h₀ t
  have hi : areaForm (deriv f t) (x-f t)-areaForm v (x-c) =
      areaForm (deriv f t-v) (x-f t)+areaForm v (c-f t) := by
    dsimp [areaForm]; ring
  rw [hi]
  calc
    _ ≤ |areaForm (deriv f t-v) (x-f t)|+|areaForm v (c-f t)| := abs_add_le _ _
    _ ≤ 2*‖deriv f t-v‖*‖x-f t‖+2*‖v‖*‖c-f t‖ :=
      add_le_add (areaForm_norm_bound _ _) (areaForm_norm_bound _ _)
    _ ≤ 2*(1/100)*(‖x‖+(1+1/100))+2*(2*Real.pi)*(1/100) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hfc)
    _ ≤ _ := by nlinarith [norm_nonneg x,Real.pi_le_four]

theorem unit_circle_center_margin (t : ℝ) :
    areaForm (angularTangent (2*Real.pi) (circlePoint 1 t)) (0-circlePoint 1 t)=2*Real.pi := by
  have hh := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  dsimp [areaForm,angularTangent,circlePoint]
  linear_combination 2*Real.pi*hh

theorem near_circle_center_interior {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x, ‖f x-circlePoint 1 x‖ ≤ 1/100)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100) :
    (0:Plane) ∈ interior (tangentRegion f) := by
  apply tangentRegion_interior_of_margin (by norm_num : (0:ℝ)≤9)
    (by norm_num : (0:ℝ)<1) (near_circle_deriv_bound hf h₁)
  intro t
  have hh := near_circle_tangent_margin hf h₀ h₁ t 0
  rw [unit_circle_center_margin,norm_zero] at hh
  have hh' := (abs_le.mp hh).1
  linarith [Real.pi_gt_three]

end HYM034.Foundation.Construction
