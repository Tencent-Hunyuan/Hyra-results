module

public import HYM034.Foundation.Proofs.BirkhoffTwist

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Locally analytic changes of coordinates preserve the order of a
nearby difference. This is a bound for the actual functions. -/
theorem analytic_substitution_difference_order {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : F → G} {u v : E → F} {m : ℕ}
    (ha : AnalyticAt ℝ A 0)
    (hu : Tendsto u (𝓝 (0 : E)) (𝓝 0)) (hv : Tendsto v (𝓝 (0 : E)) (𝓝 0))
    (hd : (fun z => u z - v z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ m)) :
    (fun z => A (u z) - A (v z)) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ m) := by
  exact (ha.hasStrictFDerivAt.isBigO_sub.comp_tendsto (hu.prodMk_nhds hv)).trans hd

theorem normal_form_semiconjugacy_order {F N φ ψ : Plane → Plane} {m : ℕ}
    (haF : AnalyticAt ℝ F 0) (haN : AnalyticAt ℝ N 0)
    (haφ : AnalyticAt ℝ φ 0) (haψ : AnalyticAt ℝ ψ 0)
    (hF0 : F 0 = 0) (hN0 : N 0 = 0) (hφ0 : φ 0 = 0)
    (hli : Function.LeftInverse ψ φ) (hri : Function.RightInverse ψ φ)
    (he : (fun z => ψ (F (φ z)) - N z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m)) :
    (fun z => F (φ z) - φ (N z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m) := by
  have hψ0 := inverse_zero_of_fixed_zero hli hφ0
  have htφ : Tendsto φ (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [hφ0] using haφ.continuousAt.tendsto
  have htF : Tendsto F (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [hF0] using haF.continuousAt.tendsto
  have htψ : Tendsto ψ (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [hψ0] using haψ.continuousAt.tendsto
  have htN : Tendsto N (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [hN0] using haN.continuousAt.tendsto
  have hi (z : Plane) : φ (ψ (F (φ z))) = F (φ z) := hri _
  simpa only [Function.comp_apply, hi] using analytic_substitution_difference_order haφ
    (htψ.comp (htF.comp htφ)) htN he

/-- The initial curve will be built using the true normalizing chart.
The error can be estimated before or after that chart. -/
theorem actual_semiconjugacy_with_twist (m : ℕ) :
    ∃ (p : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = 81 / 35 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3)) ∧
      ((fun z => normalizedPlaneF (φ z) - φ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m + 4))) := by
  obtain ⟨p, φ, ψ, hp, hd, haφ, haψ, hi, hr, h0, hω, hjet, he⟩ :=
    actual_finite_birkhoff_with_twist m
  refine ⟨p, φ, ψ, hp, hd, haφ, haψ, hi, hr, h0, hω, hjet, ?_⟩
  exact normal_form_semiconjugacy_order analyticAt_normalizedPlaneF
    (analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) 0)
    (haφ 0) (haψ 0) normalizedPlaneF_zero (rotationNormalForm_zero _) h0 hi hr he

end HYM034.Foundation.Construction
