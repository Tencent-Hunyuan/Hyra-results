module

public import HYM034.Foundation.Proofs.InvariantCurveRegularity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

theorem circlePoint_smooth (r : ℝ) : ContDiff ℝ ∞ (circlePoint r) := by
  change ContDiff ℝ ∞ (fun t : ℝ => (r*Real.cos (2*Real.pi*t),r*Real.sin (2*Real.pi*t)))
  fun_prop

theorem iteratedDeriv_linear_map (L : Plane →L[ℝ] Plane) {f : ℝ → Plane}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun t => L (f t)) = fun t => L (iteratedDeriv n f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := (hf.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) t).hasDerivAt
    have hh := (L.hasFDerivAt.comp_hasDerivAt t hd).deriv
    simpa only [iteratedDeriv_succ,Function.comp_def] using! hh

def normalizeCurve (r : ℝ) (f : ℝ → Plane) : ℝ → Plane :=
  fun t => r⁻¹ • thetaEquiv (f t)

theorem normalizeCurve_smooth {r : ℝ} {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (normalizeCurve r f) := by
  unfold normalizeCurve
  exact (thetaEquiv.contDiff.comp hf).const_smul _

theorem normalizeCurve_periodic {r : ℝ} {f : ℝ → Plane} (hp : Function.Periodic f 1) :
    Function.Periodic (normalizeCurve r f) 1 := by
  intro t
  simp only [normalizeCurve,hp t]

theorem normalized_error_identity {r : ℝ} (hr : r ≠ 0) (f : ℝ → Plane) :
    (fun t => normalizeCurve r f t-circlePoint 1 t) =
    fun t => (r⁻¹ • thetaEquiv.toContinuousLinearMap)
      (f t-thetaEquiv.symm (circlePoint r t)) := by
  funext t
  simp only [smul_apply,map_sub,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  have hcircle : circlePoint r t = r • circlePoint 1 t := by
    ext <;> simp [circlePoint,smul_eq_mul]
  rw [hcircle,smul_smul,inv_mul_cancel₀ hr,one_smul]
  rfl

theorem normalized_error_bound {r : ℝ} (hr : 0 < r) {f : ℝ → Plane}
    (hf : ContDiff ℝ ∞ f) {n : ℕ} {E : ℝ} (_hE : 0 ≤ E)
    (hb : ∀ t, ‖iteratedDeriv n (fun s => f s-thetaEquiv.symm (circlePoint r s)) t‖ ≤ E*r^2)
    (t : ℝ) :
    ‖iteratedDeriv n (fun s => normalizeCurve r f s-circlePoint 1 s) t‖ ≤
      ‖thetaEquiv.toContinuousLinearMap‖*E*r := by
  rw [normalized_error_identity hr.ne']
  have he : ContDiff ℝ ∞ (fun s => f s-thetaEquiv.symm (circlePoint r s)) :=
    hf.sub (thetaEquiv.symm.contDiff.comp (circlePoint_smooth r))
  rw [iteratedDeriv_linear_map _ he]
  calc
    _ ≤ ‖r⁻¹ • thetaEquiv.toContinuousLinearMap‖*(E*r^2) :=
      ((r⁻¹ • thetaEquiv.toContinuousLinearMap).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))
    _ = _ := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
      field_simp

end HYM034.Foundation.Construction
