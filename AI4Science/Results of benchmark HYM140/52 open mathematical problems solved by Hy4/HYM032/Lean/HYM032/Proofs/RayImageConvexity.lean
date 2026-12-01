module

public import HYM032.Proofs.RayQuadraticCoordinates
public import HYM032.Proofs.ImageRegionFromBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM032.Construction

def rayQuadraticBound (b : Bool) : ℝ :=
  40000*‖rayFirst‖*‖raySecond b‖*‖rayVector b‖

theorem rayQuadraticBound_nonneg (b : Bool) : 0 ≤ rayQuadraticBound b := by
  unfold rayQuadraticBound
  positivity

theorem ray_image_convex (b : Bool) {r : ℝ} (hr : 0 < r)
    {A : Set Plane} {f : ℝ → Plane} (hA : IsCompact A)
    (hs : A ⊆ (rayPartial b).source) (hO : O ∈ interior A)
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hb : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j
      (fun s => normalizeCurve r f s-circlePoint 1 s) t‖ ≤ 1/200)
    (hrb : r*rayQuadraticBound b ≤ 1/200)
    (hfront : frontier A=(fun x => O+x) '' range f) :
    Convex ℝ (rayPartial b '' A) := by
  let g := normalizeCurve r f
  let c := fun t => quadraticPerturbation r rayFirst (raySecond b) (rayVector b) (g t)
  let H := rayOutputHomeomorph b r hr.ne'
  have hg : ContDiff ℝ ∞ g := normalizeCurve_smooth hf
  have hgp : Function.Periodic g 1 := normalizeCurve_periodic hp
  have hc : ContDiff ℝ ∞ c := quadraticPerturbation_smooth _ _ _ _ hg
  have hcp : Function.Periodic c 1 := by
    intro t
    dsimp [c]
    rw [hgp t]
  have he := quadraticPerturbation_near_circle r rayFirst (raySecond b) (rayVector b) hg hr.le hb hrb
  have h₀ : ∀ t, ‖c t-circlePoint 1 t‖ ≤ 1/100 := by
    simpa only [iteratedDeriv_zero] using he 0 (by norm_num)
  have h₁ : ∀ t, ‖deriv (fun s => c s-circlePoint 1 s) t‖ ≤ 1/100 := by
    simpa only [iteratedDeriv_one] using he 1 (by norm_num)
  have h₂ : ∀ t, ‖iteratedDeriv 2 (fun s => c s-circlePoint 1 s) t‖ ≤ 1/100 := he 2 le_rfl
  have hboundary : rayPartial b '' frontier A=H '' range c := by
    rw [hfront,image_image,← range_comp,← range_comp]
    congr 1
    funext t
    have hi := ray_quadratic_identity b r hr.ne' (g t)
    have hn : r • thetaEquiv.symm (g t)=f t := radiusHomeomorph_normalize hr.ne' f t
    simpa only [Function.comp_def,hn] using hi
  have himg := image_region_from_boundary (rayPartial b) H hA hs hO
    ((rayPartial_O b).trans (rayOutputHomeomorph_zero b r hr.ne').symm) hc hcp h₀ h₁ h₂ hboundary
  rw [himg]
  exact rayOutputHomeomorph_convex b r hr.ne' (tangentRegion_convex c)

end HYM032.Construction
