module

public import HYM034.Foundation.Proofs.SupportBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

theorem unit_circle_tangent_margin (t : ℝ) (x : Plane) :
    areaForm (angularTangent (2*Real.pi) (circlePoint 1 t)) (x-circlePoint 1 t)=
      2*Real.pi*(1-Real.cos (2*Real.pi*t)*x.1-Real.sin (2*Real.pi*t)*x.2) := by
  have hh := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  dsimp [areaForm,angularTangent,circlePoint]
  linear_combination 2*Real.pi*hh

theorem near_circle_region_norm_bound {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x, ‖f x-circlePoint 1 x‖ ≤ 1/100)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    {x : Plane} (hx : x ∈ tangentRegion f) : ‖x‖ ≤ 3 := by
  have hb (t : ℝ) : -(‖x‖/10+1) ≤
      2*Real.pi*(1-Real.cos (2*Real.pi*t)*x.1-Real.sin (2*Real.pi*t)*x.2) := by
    have hh := (abs_le.mp (near_circle_tangent_margin hf h₀ h₁ t x)).2
    rw [unit_circle_tangent_margin] at hh
    linarith [hx t]
  have h0 := hb 0
  have h2 := hb (1/2)
  have h1 := hb (1/4)
  have h3 := hb (-1/4)
  norm_num at h0
  rw [show 2*Real.pi*(1/2)=Real.pi by ring] at h2
  rw [Real.cos_pi,Real.sin_pi] at h2
  rw [show 2*Real.pi*(1/4)=Real.pi/2 by ring] at h1
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two] at h1
  rw [show 2*Real.pi*(-1/4)=-(Real.pi/2) by ring] at h3
  rw [Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two] at h3
  have hp : 0 ≤ 2*Real.pi-1 := by linarith [Real.pi_gt_three]
  have hm := mul_nonneg hp (norm_nonneg x)
  have hx1 : |x.1| ≤ 2+‖x‖/10 := by
    apply abs_le.mpr
    constructor <;> nlinarith [Real.pi_gt_three]
  have hx2 : |x.2| ≤ 2+‖x‖/10 := by
    apply abs_le.mpr
    constructor <;> nlinarith [Real.pi_gt_three]
  have hn : ‖x‖ ≤ 2+‖x‖/10 := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le hx1 hx2
  linarith

theorem near_circle_region_compact {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x, ‖f x-circlePoint 1 x‖ ≤ 1/100)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100) :
    IsCompact (tangentRegion f) := by
  apply (isCompact_closedBall (0:Plane) 3).of_isClosed_subset (tangentRegion_closed f)
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using near_circle_region_norm_bound hf h₀ h₁ hx

end HYM034.Foundation.Construction
