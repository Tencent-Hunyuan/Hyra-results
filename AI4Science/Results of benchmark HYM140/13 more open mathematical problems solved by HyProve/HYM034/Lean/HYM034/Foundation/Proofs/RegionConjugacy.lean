module

public import HYM034.Foundation.Proofs.SupportUniqueness
public import HYM034.Foundation.Proofs.CurveConvexBody
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

def conjugatePartial (e : OpenPartialHomeomorph Plane Plane) (h : Plane ≃ₜ Plane) :
    OpenPartialHomeomorph Plane Plane :=
  (h.toOpenPartialHomeomorph.trans e).trans h.symm.toOpenPartialHomeomorph

@[simp] theorem conjugatePartial_apply (e : OpenPartialHomeomorph Plane Plane)
    (h : Plane ≃ₜ Plane) (x : Plane) : conjugatePartial e h x=h.symm (e (h x)) := rfl

theorem conjugatePartial_source (e : OpenPartialHomeomorph Plane Plane)
    (h : Plane ≃ₜ Plane) (x : Plane) (hx : h x ∈ e.source) :
    x ∈ (conjugatePartial e h).source := by
  change (x ∈ (Set.univ : Set Plane) ∧ h x ∈ e.source) ∧ e (h x) ∈ (Set.univ : Set Plane)
  exact ⟨⟨mem_univ _,hx⟩,mem_univ _⟩

theorem shift_curve_image {g : ℝ → Plane} {F : Plane → Plane} {ξ : ℝ}
    (he : ∀ t, F (g t)=g (t+ξ)) : F '' range g=range g := by
  apply Subset.antisymm
  · rintro x ⟨y,⟨t,rfl⟩,rfl⟩
    exact ⟨t+ξ,(he t).symm⟩
  · rintro x ⟨t,rfl⟩
    refine ⟨g (t-ξ),mem_range_self _,?_⟩
    simpa only [sub_add_cancel] using he (t-ξ)

theorem invariant_region_from_conjugate_boundary
    (e : OpenPartialHomeomorph Plane Plane) (h : Plane ≃ₜ Plane)
    {g : ℝ → Plane} {ξ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1)
    (h₀ : ∀ x, ‖g x-circlePoint 1 x‖ ≤ 1/100)
    (h₁ : ∀ x, ‖deriv (fun t => g t-circlePoint 1 t) x‖ ≤ 1/100)
    (h₂ : ∀ x, ‖iteratedDeriv 2 (fun t => g t-circlePoint 1 t) x‖ ≤ 1/100)
    (hs : ∀ x ∈ tangentRegion g, h x ∈ e.source)
    (hfix : e (h 0)=h 0)
    (hcurve : ∀ t, e (h (g t))=h (g (t+ξ))) :
    e '' (h '' tangentRegion g)=h '' tangentRegion g := by
  obtain ⟨hc,hconv,hzero,hfront,hbd⟩ := near_circle_convex_body hg hp h₀ h₁ h₂
  have hsource : tangentRegion g ⊆ (conjugatePartial e h).source :=
    fun x hx => conjugatePartial_source e h x (hs x hx)
  have hfix' : conjugatePartial e h 0=0 := by simp [hfix]
  have hderiv (t : ℝ) : deriv g t ≠ 0 := by
    intro he
    have hh := near_circle_positive_curvature hg h₁ h₂ t
    simp [he,areaForm] at hh
  have himage : conjugatePartial e h '' frontier (tangentRegion g)=frontier (tangentRegion g) := by
    rw [hfront]
    apply shift_curve_image (ξ:=ξ)
    intro t
    simp only [conjugatePartial_apply,hcurve t,Homeomorph.symm_apply_apply]
  have hinv := partialHomeomorph_preserves_tangentRegion (conjugatePartial e h)
    hc hsource hzero hfix' hderiv himage
  calc
    e '' (h '' tangentRegion g) = h '' (conjugatePartial e h '' tangentRegion g) := by
      simp only [image_image,conjugatePartial_apply,Homeomorph.apply_symm_apply]
    _ = h '' tangentRegion g := by rw [hinv]

end HYM034.Foundation.Construction
