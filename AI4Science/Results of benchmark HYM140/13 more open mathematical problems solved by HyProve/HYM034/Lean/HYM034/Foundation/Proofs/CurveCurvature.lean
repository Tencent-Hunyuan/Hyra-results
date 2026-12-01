module

public import HYM034.Foundation.Proofs.EllipseDifferential
public import HYM034.Foundation.Proofs.InvariantCurveRegularity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- Quantitative preservation of the signed curvature numerator. This is a
pointwise differential conclusion; the global convex-body step is separate. -/
theorem positive_curvature_near_ellipse {L : Plane →L[ℝ] Plane}
    (hL : PreservesAreaForm L) {r e₁ e₂ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (f : ℝ → Plane) (t : ℝ)
    (hfirst : ‖deriv f t-deriv (fun x => L (circlePoint r x)) t‖ ≤ e₁*r^2)
    (hsecond : ‖iteratedDeriv 2 f t-iteratedDeriv 2 (fun x => L (circlePoint r x)) t‖ ≤ e₂*r^2)
    (hsmall : 2*(‖L‖*(2*Real.pi)*e₂+e₁*(‖L‖*(2*Real.pi)^2)+e₁*e₂)*r < (2*Real.pi)^3) :
    0 < areaForm (deriv f t) (iteratedDeriv 2 f t) := by
  let v := deriv (fun x => L (circlePoint r x)) t
  let w := iteratedDeriv 2 (fun x => L (circlePoint r x)) t
  have hb := areaForm_perturbation_bound v w (deriv f t-v) (iteratedDeriv 2 f t-w)
  have ev : v+(deriv f t-v)=deriv f t := by abel
  have ew : w+(iteratedDeriv 2 f t-w)=iteratedDeriv 2 f t := by abel
  rw [ev,ew,ellipse_signed_curvature_numerator hL] at hb
  have hv := ellipse_first_bound L hr.le t
  have hw := ellipse_second_bound L hr.le t
  let K := 2*(‖L‖*(2*Real.pi)*e₂+e₁*(‖L‖*(2*Real.pi)^2)+e₁*e₂)
  have hbound : 2*‖v‖*‖iteratedDeriv 2 f t-w‖+2*‖deriv f t-v‖*‖w‖+
      2*‖deriv f t-v‖*‖iteratedDeriv 2 f t-w‖ ≤ K*r^3 := by
    calc
      _ ≤ 2*((‖L‖*(2*Real.pi))*r)*(e₂*r^2)+
        2*(e₁*r^2)*((‖L‖*(2*Real.pi)^2)*r)+2*(e₁*r^2)*(e₂*r^2) := by
          gcongr
      _ ≤ 2*((‖L‖*(2*Real.pi))*r)*(e₂*r^2)+
        2*(e₁*r^2)*((‖L‖*(2*Real.pi)^2)*r)+2*e₁*e₂*r^3 := by
          have hpow : r^4 ≤ r^3 := pow_le_pow_of_le_one hr.le hr1 (by omega)
          nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*e₁*e₂ by positivity)]
      _ = K*r^3 := by dsimp [K]; ring
  have hstrict : K*r^3 < (2*Real.pi)^3*r^2 := by
    have hh := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hr)
    convert hh using 1
    dsimp [K]
    ring
  have ha := (abs_lt.mp (hb.trans_lt (hbound.trans_lt hstrict))).1
  linarith

end HYM034.Foundation.Construction
