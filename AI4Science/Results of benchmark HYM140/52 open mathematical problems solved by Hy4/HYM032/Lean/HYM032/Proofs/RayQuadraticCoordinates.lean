module

public import HYM032.Proofs.NearCircleQuadratic
public import HYM032.Proofs.RadiusHomeomorph
public import HYM032.Proofs.Geometry
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set

namespace HYM032.Construction

def rayHomeomorph (b : Bool) : Plane ≃ₜ Plane :=
  if b then VHomeomorph else Homeomorph.refl Plane

def rayLinear (b : Bool) : Plane →L[ℝ] Plane :=
  if b then dV else ContinuousLinearMap.id ℝ Plane

theorem rayHomeomorph_linear (b : Bool) (x : Plane) :
    rayHomeomorph b x=rayLinear b x := by
  cases b <;> rfl

def rayPartial (b : Bool) : OpenPartialHomeomorph Plane Plane :=
  (rayHomeomorph b).toOpenPartialHomeomorph.trans psiPartialHomeomorph

@[simp] theorem rayPartial_apply (b : Bool) (x : Plane) :
    rayPartial b x=psi (rayHomeomorph b x) := rfl

theorem rayPartial_source (b : Bool) (x : Plane)
    (hx : 0 < (rayHomeomorph b x).2) : x ∈ (rayPartial b).source :=
  ⟨mem_univ _,hx⟩

@[simp] theorem rayHomeomorph_O (b : Bool) : rayHomeomorph b O=O := by
  cases b <;> simp [rayHomeomorph,VHomeomorph]

@[simp] theorem rayPartial_O (b : Bool) : rayPartial b O=O := by
  rw [rayPartial_apply,rayHomeomorph_O]
  norm_num [psi,O]

def rayOutputHomeomorph (b : Bool) (r : ℝ) (hr : r ≠ 0) : Plane ≃ₜ Plane :=
  ((radiusHomeomorph r hr).trans (rayHomeomorph b)).trans (Homeomorph.addLeft O)

@[simp] theorem rayOutputHomeomorph_apply (b : Bool) (r : ℝ) (hr : r ≠ 0) (x : Plane) :
    rayOutputHomeomorph b r hr x=O+rayHomeomorph b (r • thetaEquiv.symm x) := rfl

@[simp] theorem rayOutputHomeomorph_zero (b : Bool) (r : ℝ) (hr : r ≠ 0) :
    rayOutputHomeomorph b r hr 0=O := by
  simp only [rayOutputHomeomorph_apply,map_zero,smul_zero,rayHomeomorph_linear,add_zero]

def rayFirst : Plane →L[ℝ] ℝ := fstL.comp thetaEquiv.symm.toContinuousLinearMap
def raySecond (b : Bool) : Plane →L[ℝ] ℝ :=
  (if b then sndL-fstL else sndL).comp thetaEquiv.symm.toContinuousLinearMap
def rayVector (b : Bool) : Plane := thetaEquiv (if b then (1,1) else (1,0))

theorem ray_quadratic_identity (b : Bool) (r : ℝ) (hr : r ≠ 0) (x : Plane) :
    rayPartial b (O+r • thetaEquiv.symm x)=
      rayOutputHomeomorph b r hr (quadraticPerturbation r rayFirst (raySecond b) (rayVector b) x) := by
  simp only [rayPartial_apply,rayOutputHomeomorph_apply,quadraticPerturbation,
    quadraticRankOne,rayVector,map_add,map_smul,ContinuousLinearEquiv.symm_apply_apply]
  cases b <;> ext <;>
    simp [rayHomeomorph,VHomeomorph,V,psi,O,rayFirst,raySecond,fstL,sndL,smul_eq_mul] <;> ring

theorem rayOutputHomeomorph_convex (b : Bool) (r : ℝ) (hr : r ≠ 0)
    {S : Set Plane} (hS : Convex ℝ S) : Convex ℝ (rayOutputHomeomorph b r hr '' S) := by
  have hh := (hS.linear_image
    ((rayLinear b).comp (r • thetaEquiv.symm.toContinuousLinearMap)).toLinearMap).translate O
  simpa only [image_image,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,
    smul_apply,rayOutputHomeomorph_apply,rayHomeomorph_linear] using! hh

end HYM032.Construction
