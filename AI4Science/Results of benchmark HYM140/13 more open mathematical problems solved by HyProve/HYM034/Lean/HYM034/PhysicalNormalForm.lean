module

public import HYM034.FiniteNormalForm
public import HYM034.Foundation.Proofs.PhysicalNormalChart

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

@[simp] theorem scaled_zero (α : ℝ) : scaled α 0 = 0 := by simp [scaled]

theorem normalizedPlane_real (α : ℝ) (z : Plane) :
    normalizedPlane α z = normalizerPlaneInv (thetaEquiv (scaled α (physicalBaseChart z))) := by
  rfl

theorem weighted_base_semiconjugacy (α : ℝ) :
    ∀ᶠ z in 𝓝 (0 : Plane), scaled α (physicalBaseChart z) = physicalBaseChart (normalizedPlane α z) := by
  have haT : AnalyticAt ℝ (scaled α) (physicalBaseChart 0) := by
    simpa using analyticAt_scaled α
  have hT : AnalyticAt ℝ (fun z => thetaEquiv (scaled α (physicalBaseChart z))) 0 :=
    (thetaEquiv.analyticAt _).comp (haT.comp analyticAt_physicalBaseChart)
  have ht : Tendsto (fun z => thetaEquiv (scaled α (physicalBaseChart z))) (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [physicalBaseChart_zero, scaled_zero, map_zero] using hT.continuousAt.tendsto
  filter_upwards [ht.eventually normalizerPlane_local_inverse.2] with z hz
  rw [normalizedPlane_real]
  change scaled α (physicalBaseChart z) = thetaEquiv.symm (normalizerPlane (normalizerPlaneInv _))
  rw [hz, ContinuousLinearEquiv.symm_apply_apply]

/-- Finite-order semiconjugacy for the actual scaled shear in physical coordinates. -/
theorem physical_normal_chart {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ (p : Polynomial ℝ) (χ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = HYM034.twist α/(quadraticCoeff α)^2 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => scaled α (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m + 4))) := by
  obtain ⟨p, φ, ψ, hp, hd, haφ, haψ, hi, hr, h0, hω, hjet, hnorm⟩ := finite_normal_form hα m
  have he := normal_form_semiconjugacy_order (analyticAt_normalizedPlane α)
    (analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) 0) (haφ 0) (haψ 0)
    (normalizedPlane_zero α) (rotationNormalForm_zero _) h0 hi hr hnorm
  let χ := physicalBaseChart ∘ φ
  have htφ : Tendsto φ (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [h0] using (haφ 0).continuousAt.tendsto
  have hab : AnalyticAt ℝ physicalBaseChart (φ 0) := by
    simpa only [h0] using analyticAt_physicalBaseChart
  have hχa : AnalyticAt ℝ χ 0 := hab.comp (haφ 0)
  have hφO : φ =O[𝓝 (0 : Plane)] (fun z => ‖z‖) := by
    have hh := hjet.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ 3))
    simp only [pow_one] at hh
    convert hh.add ((isBigO_refl (fun z : Plane => z) (𝓝 0)).norm_right) using 1
    funext z; abel
  refine ⟨p, χ, hp, hd, hχa, by simp [χ, h0], ?_, ?_, ?_⟩
  · filter_upwards [htφ.eventually physicalBaseChart_preserves_area] with z hz
    exact hz.comp (hω z)
  · have hb := (physicalBaseChart_order.comp_tendsto htφ).trans (hφO.norm_left.pow 2)
    have hj := (thetaEquiv.symm.isBigO_comp (fun z => φ z - z) (𝓝 0)).trans
      (hjet.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ 3)))
    convert hb.add hj using 1
    funext z
    simp only [Function.comp_apply, map_sub]
    dsimp [χ]
    abel
  · have hN : Tendsto (rotationNormalForm (polynomialAngle p)) (𝓝 (0 : Plane)) (𝓝 0) := by
      simpa only [rotationNormalForm_zero] using
        (analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) 0).continuousAt.tendsto
    have hF : Tendsto (normalizedPlane α) (𝓝 (0 : Plane)) (𝓝 0) := by
      simpa only [normalizedPlane_zero] using (analyticAt_normalizedPlane α).continuousAt.tendsto
    have hh := analytic_substitution_difference_order analyticAt_physicalBaseChart
      (hF.comp htφ) (htφ.comp hN) he
    apply hh.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [htφ.eventually (weighted_base_semiconjugacy α)] with z hz
    dsimp [χ]
    rw [hz]

end HYM034.Weighted
