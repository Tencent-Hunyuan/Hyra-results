module

public import HYM034.Foundation.Proofs.SupportCompact
public import HYM034.Foundation.Proofs.SupportBoundary
public import HYM034.Foundation.Proofs.CurveCurvature
public import HYM034.Foundation.Proofs.NormalizedInvariantCurve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

theorem near_circle_positive_curvature {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (h₂ : ∀ x, ‖iteratedDeriv 2 (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (t : ℝ) : 0 < areaForm (deriv f t) (iteratedDeriv 2 f t) := by
  let L := ContinuousLinearMap.id ℝ Plane
  have hL : PreservesAreaForm L := fun _ _ => rfl
  have hfirst : ‖deriv f t-deriv (fun s => L (circlePoint 1 s)) t‖ ≤ (1/100)*1^2 := by
    have he := iteratedDeriv_fun_sub (x:=t)
      (hf.contDiffAt.of_le (show (1:ℕ) ≤ (∞ : WithTop ℕ∞) by simp))
      ((circlePoint_smooth 1).contDiffAt.of_le (show (1:ℕ) ≤ (∞ : WithTop ℕ∞) by simp))
    simp only [iteratedDeriv_one] at he
    have hh := h₁ t
    rw [he] at hh
    simpa only [L,ContinuousLinearMap.id_apply,one_pow,mul_one] using hh
  have hsecond : ‖iteratedDeriv 2 f t-iteratedDeriv 2 (fun s => L (circlePoint 1 s)) t‖ ≤ (1/100)*1^2 := by
    have he := iteratedDeriv_fun_sub (x:=t)
      (hf.contDiffAt.of_le (show (2:ℕ) ≤ (∞ : WithTop ℕ∞) by simp))
      ((circlePoint_smooth 1).contDiffAt.of_le (show (2:ℕ) ≤ (∞ : WithTop ℕ∞) by simp))
    have hh := h₂ t
    rw [he] at hh
    simpa only [L,ContinuousLinearMap.id_apply,one_pow,mul_one] using hh
  apply positive_curvature_near_ellipse hL (by norm_num) le_rfl
    (by norm_num) (by norm_num) f t hfirst hsecond
  simp only [L,ContinuousLinearMap.norm_id,one_mul,mul_one]
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hp3 : (6:ℝ)^3 < (2*Real.pi)^3 := by gcongr; linarith [Real.pi_gt_three]
  nlinarith [Real.pi_le_four]

/-- A fully quantified C2 criterion for the actual convex region bounded by a
periodic curve. No Jordan-curve or convexity premise is added. -/
theorem near_circle_convex_body {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f 1)
    (h₀ : ∀ x, ‖f x-circlePoint 1 x‖ ≤ 1/100)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (h₂ : ∀ x, ‖iteratedDeriv 2 (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100) :
    IsCompact (tangentRegion f) ∧ Convex ℝ (tangentRegion f) ∧
      (0:Plane) ∈ interior (tangentRegion f) ∧ frontier (tangentRegion f)=range f ∧
      ∀ x ∈ tangentRegion f, ‖x‖ ≤ 3 := by
  refine ⟨near_circle_region_compact hf h₀ h₁,tangentRegion_convex f,
    near_circle_center_interior hf h₀ h₁,?_,fun _ hx => near_circle_region_norm_bound hf h₀ h₁ hx⟩
  exact tangentRegion_frontier_eq hf hp (by norm_num : (0:ℝ)≤9)
    (near_circle_deriv_bound hf h₁) (near_circle_positive_curvature hf h₁ h₂)
    (tangentRegion_contains_curve hf hp h₁ h₂)

theorem actual_closed_convex_curves (η : ℝ) (hη : 0 < η) :
    ∃ (r ξ : ℝ) (f : ℝ → Plane),
      0 < r ∧ r < η ∧ ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∀ t, localT (f t)=f (t+ξ)) ∧
      IsCompact (tangentRegion (normalizeCurve r f)) ∧
      Convex ℝ (tangentRegion (normalizeCurve r f)) ∧
      (0:Plane) ∈ interior (tangentRegion (normalizeCurve r f)) ∧
      frontier (tangentRegion (normalizeCurve r f))=range (normalizeCurve r f) ∧
      ∀ x ∈ tangentRegion (normalizeCurve r f), ‖x‖ ≤ 3 := by
  obtain ⟨r,ξ,f,hr,hrη,hf,hp,hinv,hb⟩ := normalized_invariant_curves η (1/100) hη (by norm_num)
  refine ⟨r,ξ,f,hr,hrη,hf,hp,hinv,?_⟩
  apply near_circle_convex_body (normalizeCurve_smooth hf) (normalizeCurve_periodic hp)
  · simpa only [iteratedDeriv_zero] using hb 0 (by norm_num)
  · simpa only [iteratedDeriv_one] using hb 1 (by norm_num)
  · exact hb 2 le_rfl

end HYM034.Foundation.Construction
