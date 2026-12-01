module

public import HYM034.Foundation.Proofs.SupportBoundary
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology

namespace HYM034.Foundation.Construction

def areaLinear (v : Plane) : Plane →L[ℝ] ℝ := v.1 • sndL-v.2 • fstL

theorem areaLinear_apply (v w : Plane) : areaLinear v w=areaForm v w := by
  simp [areaLinear,areaForm,fstL,sndL]

theorem areaLinear_ne_zero {v : Plane} (hv : v ≠ 0) : areaLinear v ≠ 0 := by
  intro he
  have h1 := congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) he
  have h2 := congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) he
  simp [areaLinear_apply,areaForm] at h1 h2
  exact hv (Prod.ext h1 h2)

theorem compact_subset_tangentRegion {B : Set Plane} {f : ℝ → Plane}
    (hB : IsCompact B) (hv : ∀ t, deriv f t ≠ 0)
    (hfront : frontier B ⊆ tangentRegion f) : B ⊆ tangentRegion f := by
  intro x hx t
  let L := areaLinear (deriv f t)
  obtain ⟨z,hz,hmin⟩ := hB.exists_isMinOn ⟨x,hx⟩ L.continuous.continuousOn
  have hn : z ∉ interior B := by
    intro hi
    have hh := (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hi)).hasFDerivAt_eq_zero L.hasFDerivAt
    exact areaLinear_ne_zero (hv t) hh
  have hzF : z ∈ frontier B := ⟨subset_closure hz,hn⟩
  have hh := hfront hzF t
  have hm := hmin hx
  change areaLinear (deriv f t) z ≤ areaLinear (deriv f t) x at hm
  simp only [areaLinear_apply,areaForm,Prod.fst_sub,Prod.snd_sub] at hm hh ⊢
  linarith

theorem convex_subset_closed_of_frontier {C B : Set Plane}
    (hC : Convex ℝ C) (hc : IsClosed C) (hb : IsClosed B)
    (hfront : frontier B ⊆ frontier C)
    (hint : (interior C ∩ interior B).Nonempty) : C ⊆ B := by
  have his : interior C ⊆ interior B := by
    apply hC.interior.isPreconnected.subset_of_closure_inter_subset isOpen_interior hint
    intro x hx
    by_contra hn
    have hxB : x ∈ closure B := closure_mono interior_subset hx.1
    have hxF : x ∈ frontier C := hfront ⟨hxB,hn⟩
    exact hxF.2 hx.2
  have he : closure (interior C)=C :=
    (hC.closure_interior_eq_closure_of_nonempty_interior hint.left).trans hc.closure_eq
  rw [← he]
  exact (closure_mono his).trans (closure_minimal interior_subset hb)

theorem tangentRegion_unique_compact {B : Set Plane} {f : ℝ → Plane}
    (hB : IsCompact B) (hv : ∀ t, deriv f t ≠ 0)
    (hfront : frontier B=frontier (tangentRegion f))
    (hint : (interior (tangentRegion f) ∩ interior B).Nonempty) : B=tangentRegion f := by
  apply Subset.antisymm
  · apply compact_subset_tangentRegion hB hv
    rw [hfront]
    exact (tangentRegion_closed f).frontier_subset
  · exact convex_subset_closed_of_frontier (tangentRegion_convex f)
      (tangentRegion_closed f) hB.isClosed (hfront ▸ Subset.rfl) hint

theorem partialHomeomorph_image_frontier (e : OpenPartialHomeomorph Plane Plane)
    {A : Set Plane} (hA : IsCompact A) (hs : A ⊆ e.source) :
    e '' frontier A=frontier (e '' A) := by
  have hi : e.IsImage A (e '' A) := by
    intro x hx
    constructor
    · rintro ⟨y,hy,he⟩
      exact (e.injOn (hs hy) hx he) ▸ hy
    · exact fun ha => mem_image_of_mem e ha
  have hB : IsCompact (e '' A) := hA.image_of_continuousOn (e.continuousOn.mono hs)
  have hsf : frontier A ⊆ e.source := hA.isClosed.frontier_subset.trans hs
  have htf : frontier (e '' A) ⊆ e.target :=
    hB.isClosed.frontier_subset.trans (by rintro _ ⟨x,hx,rfl⟩; exact e.map_source (hs hx))
  simpa only [inter_eq_right.mpr hsf,inter_eq_right.mpr htf] using hi.frontier.image_eq


theorem partialHomeomorph_preserves_tangentRegion (e : OpenPartialHomeomorph Plane Plane)
    {f : ℝ → Plane} (hc : IsCompact (tangentRegion f))
    (hs : tangentRegion f ⊆ e.source) (hzero : (0:Plane) ∈ interior (tangentRegion f))
    (hfix : e 0=0) (hv : ∀ t, deriv f t ≠ 0)
    (hfront : e '' frontier (tangentRegion f)=frontier (tangentRegion f)) :
    e '' tangentRegion f=tangentRegion f := by
  have hb := hc.image_of_continuousOn (e.continuousOn.mono hs)
  apply tangentRegion_unique_compact hb hv
  · rw [← partialHomeomorph_image_frontier e hc hs]
    exact hfront
  · refine ⟨0,hzero,?_⟩
    have ho := e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs)
    apply interior_maximal (image_mono interior_subset) ho
    exact ⟨0,hzero,hfix⟩

end HYM034.Foundation.Construction
