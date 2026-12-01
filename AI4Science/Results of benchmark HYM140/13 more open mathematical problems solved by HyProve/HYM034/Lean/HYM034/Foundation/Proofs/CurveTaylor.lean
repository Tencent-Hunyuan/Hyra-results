module

public import HYM034.Foundation.Proofs.PlaneFourier
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- A global second-derivative bound controls the actual chord remainder.
The bound is valid in both orientations of the parameter interval. -/
theorem curve_taylor_remainder_bound {f : ℝ → Plane} {B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (hb : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ B) (t u : ℝ) :
    ‖f u-f t-(u-t) • deriv f t‖ ≤ B*|u-t|^2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hdf : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using
      ContDiff.differentiable_iteratedDeriv 1 hf (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1)
  have hv (x y : ℝ) : ‖deriv f y-deriv f x‖ ≤ B*|y-x| := by
    have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hdf x) (fun x _ => by simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hb x)
      (Set.mem_univ x) (Set.mem_univ y)
    simpa only [Real.norm_eq_abs] using hh
  let F : ℝ → Plane := fun x => f x-f t-(x-t) • deriv f t
  have hF (x : ℝ) : HasDerivAt F (deriv f x-deriv f t) x := by
    have hh := ((hd x).hasDerivAt.sub_const (f t)).sub
      (((hasDerivAt_id x).sub_const t).smul_const (deriv f t))
    simpa only [F,Pi.sub_apply,id_eq,one_smul] using! hh
  have hbF (x : ℝ) (hx : x ∈ segment ℝ t u) : ‖deriv f x-deriv f t‖ ≤ B*|u-t| := by
    apply (hv t x).trans
    apply mul_le_mul_of_nonneg_left _ hB
    simpa only [Real.norm_eq_abs] using norm_sub_le_of_mem_segment hx
  have hh := (convex_segment t u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hF x).hasDerivWithinAt) hbF (left_mem_segment ℝ t u) (right_mem_segment ℝ t u)
  simpa only [F,sub_self,zero_smul,sub_zero,Real.norm_eq_abs,pow_two,mul_assoc] using hh

end HYM034.Foundation.Construction
