module

public import HYM034.Foundation.Proofs.CurveSupport
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

def tangentRegion (f : ℝ → Plane) : Set Plane :=
  {x | ∀ t, 0 ≤ areaForm (deriv f t) (x-f t)}

theorem tangentRegion_convex (f : ℝ → Plane) : Convex ℝ (tangentRegion f) := by
  intro x hx y hy a b ha hb hab t
  have he : areaForm (deriv f t) (a • x+b • y-f t) =
      a*areaForm (deriv f t) (x-f t)+b*areaForm (deriv f t) (y-f t) := by
    dsimp [areaForm]
    linear_combination (f t).2*(deriv f t).1*hab-(f t).1*(deriv f t).2*hab
  rw [he]
  exact add_nonneg (mul_nonneg ha (hx t)) (mul_nonneg hb (hy t))

theorem tangentRegion_closed (f : ℝ → Plane) : IsClosed (tangentRegion f) := by
  have he : tangentRegion f = ⋂ t, {x | 0 ≤ areaForm (deriv f t) (x-f t)} := by
    ext x; simp [tangentRegion]
  rw [he]
  apply isClosed_iInter
  intro t
  apply isClosed_le continuous_const
  dsimp [areaForm]
  fun_prop

theorem periodic_to_interval {β : Type*} {f : ℝ → β}
    (hf : Function.Periodic f 1) (a t : ℝ) :
    ∃ s ∈ Ico a (a+1), f s=f t := by
  refine ⟨toIcoMod (by norm_num : (0:ℝ)<1) a t,toIcoMod_mem_Ico _ _ _,?_⟩
  rw [toIcoMod]
  exact hf.sub_zsmul_eq _

theorem periodic_deriv {f : ℝ → Plane} (hf : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  have he : (fun s : ℝ => f (s+1))=f := funext hf
  have hh := deriv_comp_add_const f 1 t
  rw [he] at hh
  exact hh.symm

theorem tangentRegion_contains_curve {f : ℝ → Plane}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1)
    (h₁ : ∀ x, ‖deriv (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100)
    (h₂ : ∀ x, ‖iteratedDeriv 2 (fun t => f t-circlePoint 1 t) x‖ ≤ 1/100) :
    range f ⊆ tangentRegion f := by
  rintro x ⟨u,rfl⟩ t
  obtain ⟨v,hv,he⟩ := periodic_to_interval hper (t-1/2) u
  have hdiff : |v-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hh := unit_circle_support_bound hf h₁ h₂ t (v-t) hdiff
  rw [add_sub_cancel,he] at hh
  exact (sq_nonneg _).trans hh

theorem tangentRegion_interior_of_margin {f : ℝ → Plane} {x : Plane}
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε)
    (hbound : ∀ t, ‖deriv f t‖ ≤ N)
    (hmargin : ∀ t, ε ≤ areaForm (deriv f t) (x-f t)) :
    x ∈ interior (tangentRegion f) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨ε/(2*N+1),by positivity,?_⟩
  intro y hy t
  have hdist : ‖y-x‖ < ε/(2*N+1) := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
  have hh : |areaForm (deriv f t) (y-x)| < ε := by
    apply lt_of_le_of_lt (areaForm_norm_bound _ _)
    have hb : 2*‖deriv f t‖*‖y-x‖ ≤ 2*N*‖y-x‖ := by gcongr; exact hbound t
    have hc := (lt_div_iff₀ (by positivity : 0 < 2*N+1)).mp hdist
    nlinarith [norm_nonneg (y-x)]
  have he : areaForm (deriv f t) (y-f t) =
      areaForm (deriv f t) (x-f t)+areaForm (deriv f t) (y-x) := by
    dsimp [areaForm]; ring
  rw [he]
  have := (abs_lt.mp hh).1
  linarith [hmargin t]

end HYM034.Foundation.Construction
