module

public import HYM034.Foundation.Proofs.ChartCircleControl

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- A nonzero mean twist for the actual physical chart, not just for the
formal normal form. The coordinate coboundary cancels exactly; the actual
linearization error is uniformly small on every sufficiently small circle. -/
theorem actual_mean_twist {p : Polynomial ℝ} {χ : Plane → Plane} {m : ℕ}
    (hp : deriv (polynomialAngle p) 0 = 81/35)
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z)
    (herr : chartDefect p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(m+4))) :
    ∃ δ > 0, ∀ r ξ : ℝ, 0 < r → r < δ →
      actionFrequency p (r^2/2) = 2*Real.pi*ξ →
      81/(280*Real.pi^2) ≤ |∫ x in (0 : ℝ)..1, chartCircleShear χ r ξ x| := by
  obtain ⟨D,C,δ₁,hD,hC,hδ₁,hbounds⟩ := chartDefect_local_bounds ha h0 hω herr
  obtain ⟨δ₂,hδ₂,hS⟩ := normalCircleShear_bounded_away_zero hp
  let τ : ℝ := 81/(280*Real.pi^2)
  let K := shearErrorConstant D 10 C
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hK : 0 ≤ K := by dsimp [K,shearErrorConstant]; positivity
  have hKp : 0 < K+1 := by linarith
  refine ⟨min δ₁ (min δ₂ (τ/(K+1))), lt_min hδ₁ (lt_min hδ₂ (div_pos hτ hKp)),?_⟩
  intro r ξ hr hrδ hξ
  have hr₁ : r < δ₁ := hrδ.trans_le (min_le_left _ _)
  have hr₂ : |r| < δ₂ := by
    rw [abs_of_pos hr]
    exact hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : K*r ≤ τ := by
    have hh := hrδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (lt_div_iff₀ hKp).mp hh
    nlinarith
  have hdata (x : ℝ) := hbounds (circlePoint r x)
    ((norm_circlePoint_le r x).trans_lt (by simpa only [abs_of_pos hr] using hr₁))
  have hdat (x : ℝ) :
      AnalyticAt ℝ χ (circlePoint r x) ∧
      AnalyticAt ℝ localT (χ (circlePoint r x)) ∧
      AnalyticAt ℝ (chartDefect p χ) (circlePoint r x) ∧
      PreservesAreaForm (fderiv ℝ χ (circlePoint r x)) ∧
      ‖fderiv ℝ χ (circlePoint r x)‖ ≤ D ∧
      ‖fderiv ℝ (chartDefect p χ) (circlePoint r x)‖ ≤ C*r^3 := by
    refine ⟨(hdata x).1,(hdata x).2.1,(hdata x).2.2.1,(hdata x).2.2.2.1,
      (hdata x).2.2.2.2.1,(hdata x).2.2.2.2.2.trans ?_⟩
    gcongr
    simpa only [abs_of_pos hr] using norm_circlePoint_le r x
  obtain ⟨hβ,he,hid,her⟩ := chartCircle_control hr hD.le hC.le hξ hdat
  have hmean := shear_mean_error_bound hβ (chartCircleCoefficient_periodic χ r) he hid her
  have hSn := hS r hr₂
  have htwice : (81/(140*Real.pi^2):ℝ) = 2*τ := by dsimp [τ]; ring
  rw [htwice] at hSn
  change |normalCircleShear p r| - K*r ≤ _ at hmean
  change τ ≤ _
  linarith

end HYM034.Foundation.Construction
