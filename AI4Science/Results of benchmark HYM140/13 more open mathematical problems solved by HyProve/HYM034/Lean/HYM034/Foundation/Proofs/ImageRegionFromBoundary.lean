module

public import HYM034.Foundation.Proofs.RegionConjugacy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

/-- A compact image is identified with the region of its normalized boundary.
All interior and boundary claims are transported by actual homeomorphisms. -/
theorem image_region_from_boundary (e : OpenPartialHomeomorph Plane Plane)
    (H : Plane ≃ₜ Plane) {A : Set Plane} {x₀ : Plane} {c : ℝ → Plane}
    (hA : IsCompact A) (hs : A ⊆ e.source) (hx : x₀ ∈ interior A)
    (hcenter : e x₀=H 0)
    (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c 1)
    (h₀ : ∀ t, ‖c t-circlePoint 1 t‖ ≤ 1/100)
    (h₁ : ∀ t, ‖deriv (fun s => c s-circlePoint 1 s) t‖ ≤ 1/100)
    (h₂ : ∀ t, ‖iteratedDeriv 2 (fun s => c s-circlePoint 1 s) t‖ ≤ 1/100)
    (hboundary : e '' frontier A=H '' range c) :
    e '' A=H '' tangentRegion c := by
  let B := H.symm '' (e '' A)
  have hcomp := hA.image_of_continuousOn (e.continuousOn.mono hs)
  have hb : IsCompact B := hcomp.image H.symm.continuous
  obtain ⟨_,_,hzero,hfront,_⟩ := near_circle_convex_body hc hp h₀ h₁ h₂
  have hfrontB : frontier B=frontier (tangentRegion c) := by
    rw [show B=H.symm '' (e '' A) from rfl,← H.symm.image_frontier,
      ← partialHomeomorph_image_frontier e hA hs,hboundary,image_image]
    simpa only [Homeomorph.symm_apply_apply,image_id'] using hfront.symm
  have hximage : e x₀ ∈ interior (e '' A) := by
    apply interior_maximal (image_mono interior_subset)
      (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs))
    exact mem_image_of_mem e hx
  have hzeroB : (0:Plane) ∈ interior B := by
    rw [show B=H.symm '' (e '' A) from rfl,← H.symm.image_interior]
    refine ⟨e x₀,hximage,?_⟩
    rw [hcenter,Homeomorph.symm_apply_apply]
  have hv (t : ℝ) : deriv c t ≠ 0 := by
    intro he
    have hh := near_circle_positive_curvature hc h₁ h₂ t
    simp [he,areaForm] at hh
  have heq := tangentRegion_unique_compact hb hv hfrontB ⟨0,hzero,hzeroB⟩
  calc
    e '' A=H '' B := by simp only [B,image_image,Homeomorph.apply_symm_apply]
    _=H '' tangentRegion c := by rw [heq]

end HYM034.Foundation.Construction
