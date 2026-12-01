module

public import HYM034.Foundation.Proofs.XRay

@[expose] public section

noncomputable section

namespace HYM034.Foundation.Construction

def upperHalfPlane : Set Plane := {x | 0 < x.2}

theorem upperHalfPlane_isOpen : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

@[fun_prop] theorem continuous_psi : Continuous psi := by
  unfold psi
  fun_prop

@[fun_prop] theorem continuous_V : Continuous V := by
  unfold V
  fun_prop

/-- The ray coordinates really form a homeomorphism on the upper half-plane. -/
def psiPartialHomeomorph : OpenPartialHomeomorph Plane Plane where
  toFun := psi
  invFun := psiInv
  source := upperHalfPlane
  target := upperHalfPlane
  map_source' := fun _ hx => hx
  map_target' := fun _ hx => hx
  left_inv' := fun x hx => psiInv_psi x (ne_of_gt hx)
  right_inv' := fun x hx => psi_psiInv x (ne_of_gt hx)
  open_source := upperHalfPlane_isOpen
  open_target := upperHalfPlane_isOpen
  continuousOn_toFun := continuous_psi.continuousOn
  continuousOn_invFun := by
    intro x hx
    have hq : x.2 ≠ 0 := ne_of_gt hx
    exact ((continuousAt_fst.div continuousAt_snd hq).prodMk
      continuousAt_snd).continuousWithinAt

def VHomeomorph : Plane ≃ₜ Plane where
  toFun := V
  invFun := VInv
  left_inv := VInv_V
  right_inv := V_VInv
  continuous_toFun := continuous_V
  continuous_invFun := by
    unfold VInv
    fun_prop

theorem interior_psi_image_nonempty {A : Set Plane}
    (hA : AboveAxis A) (hint : (interior A).Nonempty) :
    (interior (psi '' A)).Nonempty := by
  have ho : IsOpen (psi '' interior A) :=
    psiPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
      (fun x hx => hA x (interior_subset hx))
  exact (hint.image psi).mono
    (interior_maximal (Set.image_mono interior_subset) ho)

theorem interior_V_image_nonempty {A : Set Plane}
    (hint : (interior A).Nonempty) : (interior (V '' A)).Nonempty :=
  (hint.image V).mono (VHomeomorph.isOpenMap.image_interior_subset A)

theorem convexBody_psi_image {A : Set Plane}
    (hcompact : IsCompact A) (hint : (interior A).Nonempty)
    (hA : AboveAxis A) (hconv : Convex ℝ (psi '' A)) :
    IsPlanarConvexBody (psi '' A) :=
  ⟨hcompact.image continuous_psi, hconv, interior_psi_image_nonempty hA hint⟩

theorem convexBody_psi_V_image {A : Set Plane}
    (hcompact : IsCompact A) (hint : (interior A).Nonempty)
    (hVpos : AboveAxis (V '' A)) (hconv : Convex ℝ (psi '' (V '' A))) :
    IsPlanarConvexBody (psi '' (V '' A)) :=
  convexBody_psi_image (hcompact.image continuous_V)
    (interior_V_image_nonempty hint) hVpos hconv

end HYM034.Foundation.Construction
