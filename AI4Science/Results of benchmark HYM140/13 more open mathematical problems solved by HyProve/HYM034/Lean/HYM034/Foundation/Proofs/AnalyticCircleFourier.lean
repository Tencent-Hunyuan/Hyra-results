module

public import HYM034.Foundation.Proofs.PowerSeriesCircle

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Every real analytic scalar remainder of order `m` has a genuine Fourier
representation on small circles, with the same order in any fixed analytic
strip norm. Both constants are chosen before the radius of the circle. -/
theorem analytic_circle_fourier_bound {f : Plane → ℝ} {m : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (ha : AnalyticAt ℝ f 0)
    (horder : f =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      ∃ a : ℤ → ℂ, WeightedFourierSummable s a ∧ RealFourierCoefficients a ∧
        (∀ x, realFourierSeries a x = f (circlePoint r x)) ∧
        fourierNorm s a ≤ C * |r| ^ m := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨C, Q, hC, hQ, hb⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  have hz := powerSeries_lower_terms_zero hp horder
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hp.eventually_hasSum
  let δ := min η (1 / (4 * Q * Real.exp s))
  refine ⟨2 * C * (2 * Q * Real.exp s) ^ m, δ, by positivity, lt_min hη (by positivity), ?_⟩
  intro r hr
  have hrη : |r| < η := lt_of_lt_of_le hr (min_le_left _ _)
  have hrsmall : |r| < 1 / (4 * Q * Real.exp s) := lt_of_lt_of_le hr (min_le_right _ _)
  have hsmall : 2 * Q * |r| * Real.exp s ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * Q * Real.exp s)).mp hrsmall
    nlinarith
  apply powerSeries_circle_fourier_bound hs hC.le hQ.le hb hz _ hsmall
  intro x
  simpa only [zero_add] using hball (y := circlePoint r x)
    (by simpa only [dist_zero_right] using (norm_circlePoint_le r x).trans_lt hrη)

/-- The scalar-to-vector step uses the actual coordinate projections on the
plane; no formal coefficient placeholder is substituted for the map. -/
theorem analytic_plane_circle_fourier_bound {F : Plane → Plane} {m : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (ha : AnalyticAt ℝ F 0)
    (horder : F =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      ∃ a b : ℤ → ℂ, WeightedFourierSummable s a ∧ WeightedFourierSummable s b ∧
        RealFourierCoefficients a ∧ RealFourierCoefficients b ∧
        (∀ x, planeFourierSeries a b x = F (circlePoint r x)) ∧
        max (fourierNorm s a) (fourierNorm s b) ≤ C * |r| ^ m := by
  have hfst : (fun z => (F z).1) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).isBigO_comp F _).trans horder
  have hsnd : (fun z => (F z).2) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).isBigO_comp F _).trans horder
  obtain ⟨C, δ, hC, hδ, hc⟩ := analytic_circle_fourier_bound hs (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp ha) hfst
  obtain ⟨D, η, hD, hη, hd⟩ := analytic_circle_fourier_bound hs (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp ha) hsnd
  refine ⟨max C D, min δ η, lt_max_of_lt_left hC, lt_min hδ hη, ?_⟩
  intro r hr
  obtain ⟨a, ha, har, hae, han⟩ := hc r (lt_of_lt_of_le hr (min_le_left _ _))
  obtain ⟨b, hb, hbr, hbe, hbn⟩ := hd r (lt_of_lt_of_le hr (min_le_right _ _))
  refine ⟨a, b, ha, hb, har, hbr, ?_, max_le ?_ ?_⟩
  · intro x
    exact Prod.ext (hae x) (hbe x)
  · exact han.trans (mul_le_mul_of_nonneg_right (le_max_left C D) (by positivity))
  · exact hbn.trans (mul_le_mul_of_nonneg_right (le_max_right C D) (by positivity))

end HYM034.Foundation.Construction
