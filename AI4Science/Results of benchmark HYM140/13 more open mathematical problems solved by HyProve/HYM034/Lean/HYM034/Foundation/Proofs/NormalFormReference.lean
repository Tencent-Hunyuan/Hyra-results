module

public import HYM034.Foundation.Proofs.RadialJets
public import HYM034.Foundation.Proofs.SymplecticJetExtraction

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def ellipticRotation : Plane ≃L[ℝ] Plane :=
  planeRotationEquiv multiplier multiplier_mul_star

def rotationNormalForm (θ : ℝ → ℝ) (z : Plane) : Plane :=
  ellipticRotation (radialTwist θ z)

def rotationNormalInverse (θ : ℝ → ℝ) (z : Plane) : Plane :=
  radialTwist (fun r => -θ r) (ellipticRotation.symm z)

@[simp] theorem rotationNormalForm_zero (θ : ℝ → ℝ) : rotationNormalForm θ 0 = 0 := by
  simp [rotationNormalForm]

@[simp] theorem rotationNormalInverse_zero (θ : ℝ → ℝ) : rotationNormalInverse θ 0 = 0 := by
  simp [rotationNormalInverse]

theorem rotationNormalForm_inverse (θ : ℝ → ℝ) :
    Function.LeftInverse (rotationNormalInverse θ) (rotationNormalForm θ) ∧
    Function.RightInverse (rotationNormalInverse θ) (rotationNormalForm θ) := by
  constructor <;> intro z
  · simpa only [rotationNormalInverse, rotationNormalForm,
      ContinuousLinearEquiv.symm_apply_apply] using (radialTwist_inverse θ).1 z
  · change ellipticRotation (radialTwist θ
      (radialTwist (fun r => -θ r) (ellipticRotation.symm z))) = z
    rw [(radialTwist_inverse θ).2 (ellipticRotation.symm z)]
    exact ellipticRotation.apply_symm_apply z

theorem analyticAt_rotationNormalForm {θ : ℝ → ℝ} (hθ : ∀ t, AnalyticAt ℝ θ t)
    (z : Plane) : AnalyticAt ℝ (rotationNormalForm θ) z :=
  (ellipticRotation.analyticAt _).comp (analyticAt_radialTwist (hθ _))

theorem analyticAt_rotationNormalInverse {θ : ℝ → ℝ} (hθ : ∀ t, AnalyticAt ℝ θ t)
    (z : Plane) : AnalyticAt ℝ (rotationNormalInverse θ) z :=
  (analyticAt_radialTwist ((hθ _).neg)).comp (ellipticRotation.symm.analyticAt z)

theorem ellipticRotation_preserves_area (z : Plane) :
    PreservesFormAt areaForm ellipticRotation z := by
  refine ⟨ellipticRotation.differentiableAt, ?_⟩
  rw [ellipticRotation.hasFDerivAt.fderiv]
  exact planeRotationEquiv_preserves_area _ _

theorem ellipticRotation_symm_preserves_area (z : Plane) :
    PreservesFormAt areaForm ellipticRotation.symm z := by
  refine ⟨ellipticRotation.symm.differentiableAt, ?_⟩
  rw [ellipticRotation.symm.hasFDerivAt.fderiv]
  exact preservesAreaForm_symm _ (planeRotationEquiv_preserves_area _ _)

theorem rotationNormalForm_preserves_area {θ : ℝ → ℝ}
    (hθ : ∀ t, DifferentiableAt ℝ θ t) (z : Plane) :
    PreservesFormAt areaForm (rotationNormalForm θ) z :=
  (ellipticRotation_preserves_area _).comp (radialTwist_preserves_area (hθ _))

theorem rotationNormalInverse_preserves_area {θ : ℝ → ℝ}
    (hθ : ∀ t, DifferentiableAt ℝ θ t) (z : Plane) :
    PreservesFormAt areaForm (rotationNormalInverse θ) z :=
  (radialTwist_preserves_area ((hθ _).neg)).comp (ellipticRotation_symm_preserves_area z)

theorem angle_radius_order {θ : ℝ → ℝ}
    (hθ : DifferentiableAt ℝ θ 0) (hθ0 : θ 0 = 0) :
    (fun z => θ (radiusSq z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) := by
  have ht : θ =O[𝓝 (0 : ℝ)] (fun r => r) := by
    simpa only [hθ0, sub_zero] using hθ.isBigO_sub
  have hr : Tendsto radiusSq (𝓝 (0 : Plane)) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousAt, radiusSq, Prod.fst_zero, Prod.snd_zero,
      zero_pow (by omega : 2 ≠ 0), zero_add] using (analyticAt_radiusSq 0).continuousAt
  exact (ht.comp_tendsto hr).trans radiusSq_isBigO

theorem rotationNormalForm_order {θ : ℝ → ℝ}
    (hθ : DifferentiableAt ℝ θ 0) (hθ0 : θ 0 = 0) :
    (fun z => rotationNormalForm θ z - ellipticRotation z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  have he := radialTwist_order (by omega : 0 < 2) (angle_radius_order hθ hθ0)
  simpa only [rotationNormalForm, map_sub, ContinuousLinearEquiv.coe_coe] using!
    (ellipticRotation.toContinuousLinearMap.isBigO_comp _ _).trans he

theorem rotationNormalInverse_order {θ : ℝ → ℝ}
    (hθ : DifferentiableAt ℝ θ 0) (hθ0 : θ 0 = 0) :
    (fun z => rotationNormalInverse θ z - ellipticRotation.symm z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  have hneg0 : (fun r => -θ r) 0 = 0 := by simp [hθ0]
  have he := radialTwist_order (θ := fun r => -θ r) (by omega : 0 < 2)
    (angle_radius_order (θ := fun r => -θ r) hθ.neg hneg0)
  have hL := (ellipticRotation.symm.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right
  exact (he.comp_tendsto (hL.trans_tendsto tendsto_norm_zero)).trans (hL.norm_left.pow 3)

theorem rotationNormalForm_add (θ η : ℝ → ℝ) (z : Plane) :
    rotationNormalForm θ (radialTwist η z) = rotationNormalForm (fun r => θ r + η r) z := by
  simp only [rotationNormalForm, radialTwist_add]

/-- Right composition with a genuine canonical jet updates a nonlinear
reference by the same leading homogeneous term as its linear part. -/
theorem analytic_reference_update {N σ h : Plane → Plane} {n : ℕ}
    (M : Plane →L[ℝ] Plane) (haN : AnalyticAt ℝ N 0)
    (hN : (fun z => N z - M z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2))
    (hh : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)))
    (hσ : (fun z => σ z - z - h z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) :
    (fun z => N (σ z) - N z - M (h z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)) := by
  have hb := homogeneous_jet_linear_bound (by omega : 1 ≤ n + 2) hσ hh
  have he := homogeneous_jet_error hσ hh
  have hid := (isBigO_refl (fun z : Plane => z) (𝓝 0)).norm_right
  have hs := analytic_linear_substitution M haN hN hb hid he
  have hr := (M.isBigO_comp _ _).trans hσ
  convert hs.add hr using 1
  funext z
  simp only [map_sub]
  abel

end HYM034.Foundation.Construction
