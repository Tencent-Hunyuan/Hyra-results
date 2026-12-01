module

public import HYM034.Foundation.Proofs.FiniteBirkhoff
public import HYM034.Foundation.Proofs.SymplecticConjugacy

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The previously constructed, genuinely conjugated map, expressed as a
real plane map. No polynomial truncation replaces the map in this definition. -/
def normalizedPlaneF (z : Plane) : Plane :=
  Complex.equivRealProdCLM (quadraticallyNormalizedF (Complex.equivRealProdCLM.symm z))

@[simp] theorem normalizedPlaneF_zero : normalizedPlaneF 0 = 0 := by
  simp [normalizedPlaneF]

theorem analyticAt_normalizedPlaneF : AnalyticAt ℝ normalizedPlaneF 0 := by
  have ha : AnalyticAt ℝ quadraticallyNormalizedF (Complex.equivRealProdCLM.symm 0) := by
    simpa only [map_zero] using analyticAt_quadraticallyNormalizedF
  have hc := ha.comp (Complex.equivRealProdCLM.symm.analyticAt (0 : Plane))
  exact (Complex.equivRealProdCLM.analyticAt _).comp
    (f := fun z => quadraticallyNormalizedF (Complex.equivRealProdCLM.symm z)) (x := 0) hc

theorem normalizedPlaneF_preserves_area :
    ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm normalizedPlaneF z := by
  have ht : Tendsto Complex.equivRealProdCLM.symm (𝓝 (0 : Plane)) (𝓝 (0 : ℂ)) := by
    simpa only [map_zero] using Complex.equivRealProdCLM.symm.continuous.tendsto (0 : Plane)
  filter_upwards [ht.eventually quadraticallyNormalizedF_preserves_area_germ] with z hz
  exact hz.linear_conjugate Complex.equivRealProdCLM (by intros; rfl)

theorem normalizedPlaneF_order :
    (fun z => normalizedPlaneF z - ellipticRotation z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  let E := Complex.equivRealProdCLM
  have hL := (E.symm.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right
  have he := (quadraticallyNormalizedF_error.comp_tendsto
    (hL.trans_tendsto tendsto_norm_zero)).trans (hL.norm_left.pow 3)
  have hf := (E.toContinuousLinearMap.isBigO_comp _ _).trans he
  convert hf using 1
  funext z
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]
  rfl

/-- Arbitrary finite-order Birkhoff normalization of the actual map from the
submitted construction. The additional coordinate changes start in degree
three, after the already verified quadratic normalization. -/
theorem actual_finite_birkhoff (n : ℕ) :
    ∃ (p : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3)) ∧
      ((fun z => ψ (normalizedPlaneF (φ z)) - rotationNormalForm (polynomialAngle p) z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) := by
  have he : (fun z => normalizedPlaneF z - rotationNormalForm (polynomialAngle 0) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (1 + 2)) := by
    simpa [polynomialAngle, rotationNormalForm, radialTwist] using normalizedPlaneF_order
  simpa only [Nat.add_comm 1 n, Nat.add_assoc] using
    finite_birkhoff_normal_form_relative (start := 1) analyticAt_normalizedPlaneF
      normalizedPlaneF_zero normalizedPlaneF_preserves_area (by simp) he n

end HYM034.Foundation.Construction
