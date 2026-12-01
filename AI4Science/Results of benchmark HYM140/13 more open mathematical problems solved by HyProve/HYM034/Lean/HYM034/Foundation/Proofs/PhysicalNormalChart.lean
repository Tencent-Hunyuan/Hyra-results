module

public import HYM034.Foundation.Proofs.NormalFormSemiconjugacy

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def physicalBaseChart (z : Plane) : Plane := thetaEquiv.symm (normalizerPlane z)

@[simp] theorem physicalBaseChart_zero : physicalBaseChart 0 = 0 := by
  simp [physicalBaseChart]

theorem analyticAt_physicalBaseChart : AnalyticAt ℝ physicalBaseChart 0 :=
  (thetaEquiv.symm.analyticAt _).comp analyticAt_normalizerPlane

theorem physicalBaseChart_order :
    (fun z => physicalBaseChart z - thetaEquiv.symm z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) := by
  have h := analytic_quadratic_remainder analyticAt_normalizerPlane hasFDerivAt_normalizerPlane
  simp only [normalizerPlane_zero, sub_zero, ContinuousLinearMap.id_apply] at h
  simpa only [map_sub, physicalBaseChart] using
    (thetaEquiv.symm.isBigO_comp (fun z => normalizerPlane z - z) (𝓝 0)).trans h

theorem normalizedPlaneF_real (z : Plane) :
    normalizedPlaneF z = normalizerPlaneInv (thetaEquiv (localT (physicalBaseChart z))) := by
  rfl

theorem physicalBaseChart_semiconjugacy :
    ∀ᶠ z in 𝓝 (0 : Plane), localT (physicalBaseChart z) = physicalBaseChart (normalizedPlaneF z) := by
  have hT0 : localT 0 = 0 := by simp [localT_formula, Q]
  have haT : AnalyticAt ℝ localT (physicalBaseChart 0) := by
    simpa using analyticAt_localT
  have hT : AnalyticAt ℝ (fun z => thetaEquiv (localT (physicalBaseChart z))) 0 :=
    (thetaEquiv.analyticAt _).comp (haT.comp analyticAt_physicalBaseChart)
  have ht : Tendsto (fun z => thetaEquiv (localT (physicalBaseChart z))) (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [physicalBaseChart_zero, hT0, map_zero] using hT.continuousAt.tendsto
  filter_upwards [ht.eventually normalizerPlane_local_inverse.2] with z hz
  rw [normalizedPlaneF_real]
  change localT (physicalBaseChart z) = thetaEquiv.symm (normalizerPlane (normalizerPlaneInv _))
  rw [hz, ContinuousLinearEquiv.symm_apply_apply]

theorem physicalBaseChart_preserves_area :
    ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm physicalBaseChart z := by
  filter_upwards [normalizerPlane_preserves_form_germ] with z hz
  refine ⟨(thetaEquiv.symm.hasFDerivAt.comp z hz.1.hasFDerivAt).differentiableAt, ?_⟩
  change ∀ u v, areaForm ((fderiv ℝ (thetaEquiv.symm ∘ normalizerPlane) z) u)
    ((fderiv ℝ (thetaEquiv.symm ∘ normalizerPlane) z) v) = areaForm u v
  rw [(thetaEquiv.symm.hasFDerivAt.comp z hz.1.hasFDerivAt).fderiv]
  intro u v
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    show ∀ x, thetaEquiv.symm x = thetaInv x from fun _ => rfl,
    thetaInv_preservesAreaForm] using hz.2 u v

/-- Genuine physical coordinates for each finite normal form. The error is
measured for the original rational map, rather than a polynomial surrogate. -/
theorem actual_physical_normal_chart (m : ℕ) :
    ∃ (p : Polynomial ℝ) (χ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = 81 / 35 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m + 4))) := by
  obtain ⟨p, φ, ψ, hp, hd, haφ, haψ, hi, hr, h0, hω, hjet, he⟩ := actual_semiconjugacy_with_twist m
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
    have hF : Tendsto normalizedPlaneF (𝓝 (0 : Plane)) (𝓝 0) := by
      simpa only [normalizedPlaneF_zero] using analyticAt_normalizedPlaneF.continuousAt.tendsto
    have hh := analytic_substitution_difference_order analyticAt_physicalBaseChart
      (hF.comp htφ) (htφ.comp hN) he
    apply hh.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [htφ.eventually physicalBaseChart_semiconjugacy] with z hz
    dsimp [χ]
    rw [hz]

end HYM034.Foundation.Construction
