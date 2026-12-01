module

public import HYM034.Foundation.Proofs.Analyticity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def linearTEquiv : Plane ≃L[ℝ] Plane where
  toFun := linearT
  invFun := fun x => ((x.1-x.2)/2,x.1+x.2)
  map_add' := linearT.map_add
  map_smul' := linearT.map_smul
  left_inv := by
    intro x
    rw [linearT_apply]
    ext <;> dsimp <;> ring
  right_inv := by
    intro x
    rw [linearT_apply]
    ext <;> dsimp <;> ring
  continuous_toFun := linearT.continuous
  continuous_invFun := by fun_prop

theorem localT_strictDeriv : HasStrictFDerivAt localT
    linearTEquiv.toContinuousLinearMap (0:Plane) := by
  have hh := analyticAt_localT.hasStrictFDerivAt
  rw [fderiv_localT] at hh
  exact hh

def localTPartialHomeomorph : OpenPartialHomeomorph Plane Plane :=
  localT_strictDeriv.toOpenPartialHomeomorph localT

@[simp] theorem localTPartialHomeomorph_apply (x : Plane) :
    localTPartialHomeomorph x=localT x := rfl

theorem localTPartialHomeomorph_zero_source :
    (0:Plane) ∈ localTPartialHomeomorph.source :=
  localT_strictDeriv.mem_toOpenPartialHomeomorph_source

@[simp] theorem localT_zero : localT (0:Plane)=0 := by
  simp [localT]

end HYM034.Foundation.Construction
