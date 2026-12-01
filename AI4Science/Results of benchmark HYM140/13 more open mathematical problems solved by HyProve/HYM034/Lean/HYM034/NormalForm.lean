module

public import HYM034.Twist
public import HYM034.Foundation.Proofs.CubicConjugacy
public import HYM034.Foundation.Proofs.InverseJetTransfer
public import HYM034.Foundation.Proofs.SymplecticConjugacy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

private theorem analytic_linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0) :
    f =O[𝓝 (0:E)] (fun z => ‖z‖) := by
  simpa only [h0, sub_zero] using hf.differentiableAt.hasFDerivAt.isBigO_sub.norm_right

theorem analyticAt_scaled (α : ℝ) : AnalyticAt ℝ (scaled α) 0 := by
  let a := quadraticCoeff α
  have h : AnalyticAt ℝ (fun x : Plane => a⁻¹ • x) 0 := by fun_prop
  have hc : AnalyticAt ℝ (fun _ : Plane => a) 0 := analyticAt_const
  exact hc.smul ((analyticAt_dynamics α).comp_of_eq h (by simp))

theorem area_scaled {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x in 𝓝 (0:Plane), PreservesFormAt areaForm (scaled α) x := by
  let a := quadraticCoeff α
  have ha : a ≠ 0 := by dsimp [a,quadraticCoeff]; positivity
  let L := a⁻¹ • ContinuousLinearMap.id ℝ Plane
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto (0:Plane)
  filter_upwards [ht.eventually (area_dynamics α)] with x hx
  have hd := ((hx.1.hasFDerivAt.comp x L.hasFDerivAt).const_smul a)
  have he : HasFDerivAt (scaled α) (fderiv ℝ (dynamics α) (L x)) x := by
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [L, smul_smul, ha]
  refine ⟨he.differentiableAt, ?_⟩
  rw [he.fderiv]
  exact hx.2

@[simp] theorem complexDynamics_zero (α : ℝ) : complexDynamics α 0 = 0 := by
  simp [complexDynamics,scaled]

theorem analyticAt_complexDynamics (α : ℝ) : AnalyticAt ℝ (complexDynamics α) 0 := by
  exact (complexCoords.analyticAt _).comp
    (f := fun z : ℂ => scaled α (complexCoords.symm z))
    ((analyticAt_scaled α).comp_of_eq (complexCoords.symm.analyticAt (0:ℂ)) (map_zero _))

theorem area_complexDynamics {α : ℝ} (hα : 0 < α) :
    ∀ᶠ z in 𝓝 (0:ℂ), PreservesFormAt complexArea (complexDynamics α) z := by
  have ht : Tendsto complexCoords.symm (𝓝 (0:ℂ)) (𝓝 0) := by simpa using complexCoords.symm.continuous.tendsto (0:ℂ)
  filter_upwards [ht.eventually (area_scaled hα)] with z hz
  exact hz.linear_conjugate complexCoords complexCoords_preserves_form

def normalized (α : ℝ) (z : ℂ) := normalizerComplexInv (complexDynamics α (normalizerComplex z))
@[simp] theorem normalized_zero (α : ℝ) : normalized α 0 = 0 := by simp [normalized]

theorem analyticAt_normalized (α : ℝ) : AnalyticAt ℝ (normalized α) 0 := by
  have hc := (analyticAt_complexDynamics α).comp_of_eq analyticAt_normalizerComplex normalizerComplex_zero
  exact analyticAt_normalizerComplexInv.comp_of_eq hc (by simp)

theorem area_normalized {α : ℝ} (hα : 0 < α) :
    ∀ᶠ z in 𝓝 (0:ℂ), PreservesFormAt complexArea (normalized α) z := by
  have ht : Tendsto normalizerComplex (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using analyticAt_normalizerComplex.continuousAt
  have hu : Tendsto (complexDynamics α) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (analyticAt_complexDynamics α).continuousAt
  filter_upwards [normalizerComplex_preserves_area_germ, ht.eventually (area_complexDynamics hα),
    (hu.comp ht).eventually normalizerComplexInv_preserves_area_germ] with z h1 h2 h3
  exact h3.comp (h2.comp h1)

theorem normalized_cubic_jet {α : ℝ} (hα : 0 < α) :
    ∃ a c d : ℂ, (fun z => normalized α z - multiplier*z -
      complexCubic a (multiplier * (((HYM034.twist α / (quadraticCoeff α)^2 : ℝ) : ℂ) * Complex.I)) c d z)
      =O[𝓝 (0:ℂ)] (fun z => ‖z‖^4) := by
  have hφ1 := analytic_linear_bound analyticAt_normalizerComplex normalizerComplex_zero
  have hψ1 := analytic_linear_bound analyticAt_normalizerComplexInv normalizerComplexInv_zero
  have hφ2 := order_two_error normalizerComplex_second_order (complexQuadratic_isBigO h20 h11 h02)
  have hφt := hφ1.trans_tendsto tendsto_norm_zero
  have hψt := hψ1.trans_tendsto tendsto_norm_zero
  have hψ2 : (fun z => normalizerComplexInv z - z) =O[𝓝 (0:ℂ)] (fun z => ‖z‖^2) := by
    have h := ((hφ2.comp_tendsto hψt).trans (hψ1.norm_left.pow 2)).neg_left
    refine h.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [normalizerComplex_local_inverse.2] with z hz
    simp [hz]
  let u := complexDynamics α ∘ normalizerComplex
  let v := complexF ∘ normalizerComplex
  have hu := ((analytic_linear_bound (analyticAt_complexDynamics α) (complexDynamics_zero α)).comp_tendsto hφt).trans hφ1.norm_left
  have hv := ((analytic_linear_bound analyticAt_complexF complexF_zero).comp_tendsto hφt).trans hφ1.norm_left
  have hbase := ((complex_map_difference hα).comp_tendsto hφt).trans (hφ1.norm_left.pow 4)
  have hid : (fun z : ℂ => z) =O[𝓝 0] (fun z => ‖z‖) := (isBigO_refl _ _).norm_right
  have hpcomp := (complexCubic_comp_error c30 c21 c12 c03 hφ1 hid hφ2).const_mul_left (cubicChange α : ℂ)
  have hd4 : (fun z => u z - v z - cubicPerturbation α z) =O[𝓝 (0:ℂ)] (fun z => ‖z‖^4) := by
    convert hbase.add hpcomp using 1
    funext z
    dsimp [u,v,cubicPerturbation,Function.comp_def]
    ring
  have hd3 : (fun z => u z - v z) =O[𝓝 (0:ℂ)] (fun z => ‖z‖^3) := by
    convert (hd4.trans (norm_pow_isBigO_of_le (by decide : 3 ≤ 4))).add
      ((complexCubic_isBigO c30 c21 c12 c03).const_mul_left (cubicChange α : ℂ)) using 1
    funext z
    dsimp [cubicPerturbation]
    ring
  have hp := analytic_linear_substitution (ContinuousLinearMap.id ℝ ℂ)
    analyticAt_normalizerComplexInv hψ2 (u := u) (v := v) hu hv hd3
  obtain ⟨a,c,d,h0⟩ := actual_resonant_cubic_coefficient
  refine ⟨a+(cubicChange α : ℂ)*c30, c+(cubicChange α : ℂ)*c12, d+(cubicChange α : ℂ)*c03, ?_⟩
  convert (hp.add hd4).add h0 using 1
  funext z
  dsimp only [u,v,Function.comp_apply,normalized,quadraticallyNormalizedF,
    ContinuousLinearMap.id_apply,cubicPerturbation,complexCubic]
  rw [← weighted_resonance hα]
  ring

end HYM034.Weighted
