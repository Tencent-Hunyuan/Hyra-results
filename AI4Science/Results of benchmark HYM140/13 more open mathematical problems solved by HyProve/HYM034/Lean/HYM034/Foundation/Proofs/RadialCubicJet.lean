module

public import HYM034.Foundation.Proofs.NormalFormReference
public import HYM034.Foundation.Proofs.CubicPolynomials

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Express an actual real plane map in complex coordinates. -/
def complexLift (f : Plane → Plane) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (f (Complex.equivRealProdCLM z))

theorem plane_order_complex {f : Plane → Plane} {n : ℕ}
    (hf : f =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n)) :
    complexLift f =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ n) := by
  have hL := (Complex.equivRealProdCLM.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right
  have hc := (hf.comp_tendsto (hL.trans_tendsto tendsto_norm_zero)).trans (hL.norm_left.pow n)
  exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap.isBigO_comp _ _).trans hc

@[simp] theorem complexLift_sub (f g : Plane → Plane) (z : ℂ) :
    complexLift (fun x => f x - g x) z = complexLift f z - complexLift g z := by
  simp only [complexLift, map_sub]

@[simp] theorem complexLift_id (z : ℂ) : complexLift id z = z := by
  simp only [complexLift, id_eq, ContinuousLinearEquiv.symm_apply_apply]

theorem ellipticRotation_complex (z : Plane) :
    Complex.equivRealProdCLM.symm (ellipticRotation z) =
      multiplier * Complex.equivRealProdCLM.symm z :=
  planeRotationL_complex multiplier z

@[simp] theorem complexLift_rotation (z : ℂ) :
    complexLift ellipticRotation z = multiplier * z := by
  change Complex.equivRealProdCLM.symm (planeRotationL multiplier (Complex.equivRealProdCLM z)) = _
  rw [planeRotationL_complex, ContinuousLinearEquiv.symm_apply_apply]

theorem radialTwist_cubic_remainder {θ : ℝ → ℝ}
    (ha : AnalyticAt ℝ θ 0) (h0 : θ 0 = 0) :
    (fun z => radialTwist θ z - z - angularField (fun r => deriv θ 0 * r) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 5) := by
  have hd := ha.differentiableAt.hasDerivAt
  have hθ : (fun r => θ r - deriv θ 0 * r) =O[𝓝 (0 : ℝ)] (fun r => ‖r‖ ^ 2) := by
    simpa [h0, mul_comm] using analytic_quadratic_remainder ha hd.hasFDerivAt
  have hrs : Tendsto radiusSq (𝓝 (0 : Plane)) (𝓝 (0 : ℝ)) := by
    simpa [ContinuousAt, radiusSq] using (analyticAt_radiusSq 0).continuousAt
  have he : (fun z => θ (radiusSq z) - deriv θ 0 * radiusSq z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 4) := by
    simpa only [Function.comp_def, ← pow_mul] using
      (hθ.comp_tendsto hrs).trans (radiusSq_isBigO.norm_left.pow 2)
  have hf := angularField_order (θ := fun r => θ r - deriv θ 0 * r) he
  have hr := radialTwist_linear_remainder (by omega : 0 < 2)
    (angle_radius_order ha.differentiableAt h0)
  convert hr.add hf using 1
  funext z
  apply Prod.ext <;> simp [angularField] <;> ring

theorem complexLift_angularField (a : ℝ) (z : ℂ) :
    complexLift (angularField (fun r => a * r)) z = (a : ℂ) * Complex.I * z ^ 2 * star z := by
  apply Complex.ext <;>
    simp [complexLift, angularField, radiusSq, Complex.mul_re, Complex.mul_im, pow_succ] <;> ring

/-- The derivative of the normal-form angle is exactly its resonant cubic
coefficient divided by `i μ`; the remainder is an actual neighborhood estimate. -/
theorem rotationNormalForm_cubic_jet {θ : ℝ → ℝ}
    (ha : AnalyticAt ℝ θ 0) (h0 : θ 0 = 0) :
    (fun z => complexLift (rotationNormalForm θ) z - multiplier * z -
      complexCubic 0 (multiplier * ((deriv θ 0 : ℝ) : ℂ) * Complex.I) 0 0 z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hr := radialTwist_cubic_remainder ha h0
  have hp := (ellipticRotation.toContinuousLinearMap.isBigO_comp _ _).trans hr
  have hc := (plane_order_complex hp).trans (norm_pow_isBigO_of_le (by omega : 4 ≤ 5))
  convert hc using 1
  funext z
  simp only [complexLift, ContinuousLinearEquiv.coe_coe, map_sub]
  change Complex.equivRealProdCLM.symm (ellipticRotation (radialTwist θ (Complex.equivRealProdCLM z))) -
      multiplier * z - complexCubic 0 (multiplier * ((deriv θ 0 : ℝ) : ℂ) * Complex.I) 0 0 z = _
  simp only [ellipticRotation_complex, ContinuousLinearEquiv.symm_apply_apply]
  have hg := complexLift_angularField (deriv θ 0) z
  dsimp [complexLift] at hg
  rw [hg]
  simp only [complexCubic, zero_mul, zero_add, add_zero, starRingEnd_apply]
  ring

end HYM034.Foundation.Construction
