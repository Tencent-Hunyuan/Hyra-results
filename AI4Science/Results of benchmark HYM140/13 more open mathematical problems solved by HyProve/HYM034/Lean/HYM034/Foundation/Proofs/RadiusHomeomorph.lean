module

public import HYM034.Foundation.Proofs.CurveLinearTransform
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def radiusHomeomorph (r : ℝ) (hr : r ≠ 0) : Plane ≃ₜ Plane :=
  thetaEquiv.symm.toHomeomorph.trans (Homeomorph.smulOfNeZero r hr)

@[simp] theorem radiusHomeomorph_apply (r : ℝ) (hr : r ≠ 0) (x : Plane) :
    radiusHomeomorph r hr x=r • thetaEquiv.symm x := rfl

@[simp] theorem radiusHomeomorph_zero (r : ℝ) (hr : r ≠ 0) :
    radiusHomeomorph r hr 0=0 := by simp

@[simp] theorem radiusHomeomorph_normalize {r : ℝ} (hr : r ≠ 0) (f : ℝ → Plane) (t : ℝ) :
    radiusHomeomorph r hr (normalizeCurve r f t)=f t := by
  simp only [radiusHomeomorph_apply,normalizeCurve,map_smul,ContinuousLinearEquiv.symm_apply_apply,
    smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem radiusHomeomorph_norm_bound {r : ℝ} (hr : 0 < r) (x : Plane) :
    ‖radiusHomeomorph r hr.ne' x‖ ≤ r*‖thetaEquiv.symm.toContinuousLinearMap‖*‖x‖ := by
  rw [radiusHomeomorph_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  simpa only [mul_assoc] using! mul_le_mul_of_nonneg_left
    (thetaEquiv.symm.toContinuousLinearMap.le_opNorm x) hr.le

end HYM034.Foundation.Construction
