module

public import HYM034.NormalForm
public import HYM034.Foundation.Proofs.BirkhoffTwist

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

def normalizedPlane (α : ℝ) (z : Plane) :=
  Complex.equivRealProdCLM (normalized α (Complex.equivRealProdCLM.symm z))

@[simp] theorem normalizedPlane_zero (α : ℝ) : normalizedPlane α 0 = 0 := by
  simp [normalizedPlane]

@[simp] theorem complexLift_weighted (α : ℝ) (z : ℂ) :
    complexLift (normalizedPlane α) z = normalized α z := by
  simp only [complexLift,normalizedPlane,ContinuousLinearEquiv.symm_apply_apply]

theorem analyticAt_normalizedPlane (α : ℝ) : AnalyticAt ℝ (normalizedPlane α) 0 :=
  (Complex.equivRealProdCLM.analyticAt _).comp
    (f := fun z : Plane => normalized α (Complex.equivRealProdCLM.symm z))
    ((analyticAt_normalized α).comp_of_eq (Complex.equivRealProdCLM.symm.analyticAt _) (map_zero _))

theorem area_normalizedPlane {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x in 𝓝 (0:Plane), PreservesFormAt areaForm (normalizedPlane α) x := by
  have ht : Tendsto Complex.equivRealProdCLM.symm (𝓝 (0:Plane)) (𝓝 0) := by
    simpa using Complex.equivRealProdCLM.symm.continuous.tendsto (0:Plane)
  filter_upwards [ht.eventually (area_normalized hα)] with x hx
  exact hx.linear_conjugate Complex.equivRealProdCLM (by intros; rfl)

theorem normalizedPlane_order {α : ℝ} (hα : 0 < α) :
    (fun z => normalizedPlane α z - ellipticRotation z) =O[𝓝 (0:Plane)] (fun z => ‖z‖^3) := by
  let e := Complex.equivRealProdCLM
  obtain ⟨a,c,d,he⟩ := normalized_cubic_jet hα
  have h := (he.trans (norm_pow_isBigO_of_le (by decide : 3 ≤ 4))).add
    (complexCubic_isBigO a (multiplier * (((HYM034.twist α / (quadraticCoeff α)^2 : ℝ) : ℂ) * Complex.I)) c d)
  have ho := (e.symm.isBigO_comp (fun x : Plane => x) (𝓝 0)).norm_left.norm_right
  have ht : Tendsto e.symm (𝓝 (0:Plane)) (𝓝 0) := by simpa using e.symm.continuous.tendsto (0:Plane)
  have hh := (e.isBigO_comp _ _).trans ((h.comp_tendsto ht).trans (ho.pow 3))
  convert hh using 1
  funext x
  apply e.symm.injective
  simp only [Function.comp_apply,normalizedPlane,e,map_sub,ellipticRotation_complex,
    ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel]

theorem normal_form_frequency {α : ℝ} (hα : 0 < α) {p : Polynomial ℝ} {φ ψ : Plane → Plane}
    (hp : polynomialAngle p 0 = 0) (hφa : AnalyticAt ℝ φ 0) (hψa : AnalyticAt ℝ ψ 0)
    (hi : Function.LeftInverse ψ φ)
    (hφ : (fun z => φ z - z) =O[𝓝 (0:Plane)] (fun z => ‖z‖^3))
    (hG : (fun z => ψ (normalizedPlane α (φ z)) - rotationNormalForm (polynomialAngle p) z)
      =O[𝓝 (0:Plane)] (fun z => ‖z‖^4)) :
    deriv (polynomialAngle p) 0 = HYM034.twist α/(quadraticCoeff α)^2 := by
  obtain ⟨a,c,d,hF⟩ := normalized_cubic_jet hα
  have hφ' : (fun z => complexLift φ z - z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖^3) := by
    convert plane_order_complex hφ using 1
    funext z
    simp only [complexLift,map_sub,ContinuousLinearEquiv.symm_apply_apply]
  have hinv : ∀ᶠ z in 𝓝 (0 : ℂ), complexLift ψ (complexLift φ z) = z := by
    filter_upwards [] with z
    simp only [complexLift,ContinuousLinearEquiv.apply_symm_apply,hi _,
      ContinuousLinearEquiv.symm_apply_apply]
  have hN := rotationNormalForm_cubic_jet (analyticAt_polynomialAngle p 0) hp
  have he := (plane_order_complex hG).add hN
  have hG' : (fun z => complexLift ψ (normalized α (complexLift φ z)) -
      multiplier*z - complexCubic 0 (multiplier * ((deriv (polynomialAngle p) 0 : ℝ) : ℂ) * Complex.I) 0 0 z)
      =O[𝓝 (0:ℂ)] (fun z => ‖z‖^4) := by
    convert he using 1
    funext z
    simp only [complexLift_sub,complexLift_comp,complexLift_weighted]
    abel
  have hb := cubic_coefficient_invariant (analyticAt_normalized α) (analyticAt_complexLift hφa)
    (analyticAt_complexLift hψa) hinv hφ' hF hG'
  have hμ : multiplier ≠ 0 := fun h => by simpa [h] using multiplier_mul_star
  have heq := mul_left_cancel₀ hμ (by simpa only [mul_assoc] using hb.symm :
    multiplier * ((((HYM034.twist α/(quadraticCoeff α)^2 : ℝ) : ℂ)) * Complex.I) =
      multiplier * (((deriv (polynomialAngle p) 0 : ℝ) : ℂ) * Complex.I))
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero heq.symm

/-- Arbitrarily high finite order for the genuine weighted germ; the
frequency derivative is the explicitly verified coefficient. -/
theorem finite_normal_form {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ (p : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = HYM034.twist α/(quadraticCoeff α)^2 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0:Plane)] (fun z => ‖z‖^3)) ∧
      ((fun z => ψ (normalizedPlane α (φ z)) - rotationNormalForm (polynomialAngle p) z)
        =O[𝓝 (0:Plane)] (fun z => ‖z‖^(n+4))) := by
  have hinit : (fun z => normalizedPlane α z - rotationNormalForm (polynomialAngle 0) z)
      =O[𝓝 (0:Plane)] (fun z => ‖z‖^(1+2)) := by
    simpa [polynomialAngle,rotationNormalForm,radialTwist] using normalizedPlane_order hα
  obtain ⟨p,φ,ψ,hp,hφa,hψa,hi,hr,h0,hω,hjet,he⟩ :=
    finite_birkhoff_normal_form_relative (start := 1) (analyticAt_normalizedPlane α)
      (normalizedPlane_zero α) (area_normalizedPlane hα) (by simp) hinit (n+1)
  refine ⟨p,φ,ψ,hp, normal_form_frequency hα hp (hφa 0) (hψa 0) hi hjet
    (he.trans (norm_pow_isBigO_of_le (by omega))), hφa,hψa,hi,hr,h0,hω,hjet, ?_⟩
  simpa only [show 1 + (n+1) + 2 = n+4 by omega] using he

end HYM034.Weighted
