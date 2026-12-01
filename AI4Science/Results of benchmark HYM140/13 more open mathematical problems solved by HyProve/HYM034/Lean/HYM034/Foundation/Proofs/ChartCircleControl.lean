module

public import HYM034.Foundation.Proofs.ChartCircleShear

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem chartCircle_control {p : Polynomial ℝ} {χ : Plane → Plane} {r ξ D C : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hξ : actionFrequency p (r^2/2) = 2*Real.pi*ξ)
    (hdata : ∀ x : ℝ,
      AnalyticAt ℝ χ (circlePoint r x) ∧
      AnalyticAt ℝ localT (χ (circlePoint r x)) ∧
      AnalyticAt ℝ (chartDefect p χ) (circlePoint r x) ∧
      PreservesAreaForm (fderiv ℝ χ (circlePoint r x)) ∧
      ‖fderiv ℝ χ (circlePoint r x)‖ ≤ D ∧
      ‖fderiv ℝ (chartDefect p χ) (circlePoint r x)‖ ≤ C*r^3) :
    Continuous (chartCircleCoefficient χ r) ∧
    Continuous (chartCircleError p χ r ξ) ∧
    (∀ x, chartCircleShear χ r ξ x = normalCircleShear p r +
      chartCircleCoefficient χ r (x+ξ) - chartCircleCoefficient χ r x +
      chartCircleError p χ r ξ x) ∧
    (∀ x, |chartCircleError p χ r ξ x| ≤ shearErrorConstant D 10 C * r) := by
  let v := fun x => angularTangent (2*Real.pi) (circlePoint r x)
  let A := fun x => fderiv ℝ χ (circlePoint r x)
  let E := fun x => fderiv ℝ (chartDefect p χ) (circlePoint r x)
  have hv : Continuous v := by dsimp [v,angularTangent,circlePoint]; fun_prop
  have hA : Continuous A := continuous_iff_continuousAt.mpr (fun x =>
    (hdata x).1.fderiv.continuousAt.comp (circlePoint_continuous r).continuousAt)
  have hE : Continuous E := continuous_iff_continuousAt.mpr (fun x =>
    (hdata x).2.2.1.fderiv.continuousAt.comp (circlePoint_continuous r).continuousAt)
  have hn (x : ℝ) : v x ≠ 0 := angularTangent_ne_zero
    (by positivity) (circlePoint_ne_zero hr.ne' x)
  have hAn (x : ℝ) : A x (v x) ≠ 0 := area_preserving_nonzero (hdata x).2.2.2.1 (hn x)
  have hβ : Continuous (chartCircleCoefficient χ r) := continuous_frameChangeCoefficient hA hv hn hAn
  have hphys : Continuous (chartCircleTangent χ r) := hA.clm_apply hv
  have hphysShift : Continuous (fun x => chartCircleTangent χ r (x+ξ)) :=
    hphys.comp (continuous_id.add continuous_const)
  have he : Continuous (chartCircleError p χ r ξ) :=
    continuous_frame_first hphysShift
      (hE.clm_apply ((continuous_normalCompanion hv hn).sub (hβ.smul hv)))
      (fun x => hAn (x+ξ))
  refine ⟨hβ,he,?_,?_⟩
  · intro x
    exact chartCircleShear_identity hr.ne' hξ
      ⟨(hdata x).1.differentiableAt,(hdata x).2.2.2.1⟩
      ⟨(hdata (x+ξ)).1.differentiableAt,(hdata (x+ξ)).2.2.2.1⟩
      (hdata x).2.1.differentiableAt
  · intro x
    have hvbound (t : ℝ) : ‖v t‖ ≤ 10*r :=
      (circle_tangent_bound hr.le t).trans (by nlinarith [Real.pi_lt_four])
    have hnormal (t : ℝ) : ‖normalCompanion (v t)‖ ≤ 10/r := by
      apply (circle_normal_bound hr t).trans
      have hh : (1:ℝ)/(2*Real.pi) ≤ 10 := by
        apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
        linarith [Real.pi_gt_three]
      simpa only [div_div] using div_le_div_of_nonneg_right hh hr.le
    exact frame_change_error_scaled hr hD (by norm_num) hC
      (hdata x).2.2.2.1 (hdata (x+ξ)).2.2.2.1 (hn x) (hn (x+ξ))
      (hdata x).2.2.2.2.1 (hdata (x+ξ)).2.2.2.2.1
      (hvbound x) (hnormal x) (hnormal (x+ξ)) (hdata x).2.2.2.2.2

end HYM034.Foundation.Construction
