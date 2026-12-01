module

public import HYM034.Foundation.Proofs.ActualBirkhoff
public import HYM034.Foundation.Proofs.CubicInvariance
public import HYM034.Foundation.Proofs.RadialCubicJet

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem analyticAt_complexLift {f : Plane → Plane}
    (ha : AnalyticAt ℝ f 0) : AnalyticAt ℝ (complexLift f) 0 := by
  have hf : AnalyticAt ℝ f (Complex.equivRealProdCLM 0) := by simpa only [map_zero] using! ha
  exact (Complex.equivRealProdCLM.symm.analyticAt _).comp
    (f := fun z => f (Complex.equivRealProdCLM z)) (x := 0)
    (hf.comp (Complex.equivRealProdCLM.analyticAt 0))

@[simp] theorem complexLift_comp (f g : Plane → Plane) (z : ℂ) :
    complexLift (fun x => f (g x)) z = complexLift f (complexLift g z) := by
  simp only [complexLift, ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem complexLift_normalizedPlaneF (z : ℂ) :
    complexLift normalizedPlaneF z = quadraticallyNormalizedF z := by
  simp only [complexLift, normalizedPlaneF, ContinuousLinearEquiv.symm_apply_apply]

/-- Any true normal form obtained by a change tangent to the identity through
quadratic order retains the explicitly computed nonzero twist. -/
theorem actual_normal_form_twist {p : Polynomial ℝ} {φ ψ : Plane → Plane}
    (hp0 : polynomialAngle p 0 = 0)
    (haφ : AnalyticAt ℝ φ 0) (haψ : AnalyticAt ℝ ψ 0)
    (hinv : Function.LeftInverse ψ φ)
    (hφ : (fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3))
    (hG : (fun z => ψ (normalizedPlaneF (φ z)) - rotationNormalForm (polynomialAngle p) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 4)) :
    deriv (polynomialAngle p) 0 = 81 / 35 := by
  obtain ⟨a, c, d, hF⟩ := actual_resonant_cubic_coefficient
  have hφ' : (fun z => complexLift φ z - z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
    convert plane_order_complex hφ using 1
    funext z
    simp only [complexLift, map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have hi : ∀ᶠ z in 𝓝 (0 : ℂ), complexLift ψ (complexLift φ z) = z := by
    filter_upwards [] with z
    simp only [complexLift, ContinuousLinearEquiv.apply_symm_apply,
      hinv (Complex.equivRealProdCLM z), ContinuousLinearEquiv.symm_apply_apply]
  have hN := rotationNormalForm_cubic_jet (analyticAt_polynomialAngle p 0) hp0
  have he := (plane_order_complex hG).add hN
  have hG' : (fun z => complexLift ψ (quadraticallyNormalizedF (complexLift φ z)) -
      multiplier * z - complexCubic 0 (multiplier * ((deriv (polynomialAngle p) 0 : ℝ) : ℂ) * Complex.I) 0 0 z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
    convert he using 1
    funext z
    simp only [complexLift_sub, complexLift_comp, complexLift_normalizedPlaneF]
    abel
  have hb := cubic_coefficient_invariant analyticAt_quadraticallyNormalizedF
    (analyticAt_complexLift haφ) (analyticAt_complexLift haψ) hi hφ' hF hG'
  rw [betaComputed_eq_beta, beta_eq_mul_twist] at hb
  have hμ : multiplier ≠ 0 := by
    intro hz
    have h := multiplier_mul_star
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have heq : ((deriv (polynomialAngle p) 0 : ℝ) : ℂ) * Complex.I = 81 * Complex.I / 35 := by
    apply mul_left_cancel₀ hμ
    simpa only [mul_assoc] using hb
  have him := congrArg Complex.im heq
  norm_num at him
  exact him

/-- The actual finite normal forms have the nonzero twist required in the
later invariant-curve step. This theorem does not assume that step. -/
theorem actual_finite_birkhoff_with_twist (n : ℕ) :
    ∃ (p : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = 81 / 35 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3)) ∧
      ((fun z => ψ (normalizedPlaneF (φ z)) - rotationNormalForm (polynomialAngle p) z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 4))) := by
  obtain ⟨p, φ, ψ, hp, haφ, haψ, hi, hr, h0, hω, hjet, he⟩ := actual_finite_birkhoff (n + 1)
  refine ⟨p, φ, ψ, hp, ?_, haφ, haψ, hi, hr, h0, hω, hjet, ?_⟩
  · apply actual_normal_form_twist hp (haφ 0) (haψ 0) hi hjet
    exact he.trans (norm_pow_isBigO_of_le (by omega : 4 ≤ n + 1 + 3))
  · simpa only [Nat.add_assoc] using he

end HYM034.Foundation.Construction
