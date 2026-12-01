module

public import HYM034.Foundation.Proofs.PhysicalNormalChart
public import HYM034.Foundation.Proofs.UniformDerivativeBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def chartDefect (p : Polynomial ℝ) (χ : Plane → Plane) (z : Plane) : Plane :=
  localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z)

theorem analyticAt_chartDefect {p : Polynomial ℝ} {χ : Plane → Plane}
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0) : AnalyticAt ℝ (chartDefect p χ) 0 := by
  have ht : AnalyticAt ℝ localT (χ 0) := by simpa only [h0] using analyticAt_localT
  have hn := analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) (0 : Plane)
  have hc : AnalyticAt ℝ χ (rotationNormalForm (polynomialAngle p) 0) := by simpa using ha
  exact (ht.comp ha).sub (hc.comp hn)

theorem chartDefect_chain {p : Polynomial ℝ} {χ : Plane → Plane} {z : Plane}
    (ha : DifferentiableAt ℝ χ z)
    (hb : DifferentiableAt ℝ χ (rotationNormalForm (polynomialAngle p) z))
    (ht : DifferentiableAt ℝ localT (χ z)) :
    ∀ v, fderiv ℝ localT (χ z) (fderiv ℝ χ z v) =
      fderiv ℝ χ (rotationNormalForm (polynomialAngle p) z)
        (fderiv ℝ (rotationNormalForm (polynomialAngle p)) z v) +
      fderiv ℝ (chartDefect p χ) z v := by
  have hn := (analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) z).differentiableAt
  have hd := ((ht.hasFDerivAt.comp z ha.hasFDerivAt).sub
    (hb.hasFDerivAt.comp z hn.hasFDerivAt)).fderiv
  change fderiv ℝ (chartDefect p χ) z = _ at hd
  intro v
  rw [hd, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- Uniform local bounds used by the coordinate-change estimate. The
linearization error is cubic because the map defect is at least quartic. -/
theorem chartDefect_local_bounds {p : Polynomial ℝ} {χ : Plane → Plane} {m : ℕ}
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z)
    (herr : chartDefect p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(m+4))) :
    ∃ D C δ : ℝ, 0 < D ∧ 0 < C ∧ 0 < δ ∧
      ∀ z : Plane, ‖z‖ < δ →
        AnalyticAt ℝ χ z ∧ AnalyticAt ℝ localT (χ z) ∧
        AnalyticAt ℝ (chartDefect p χ) z ∧
        PreservesAreaForm (fderiv ℝ χ z) ∧
        ‖fderiv ℝ χ z‖ ≤ D ∧ ‖fderiv ℝ (chartDefect p χ) z‖ ≤ C*‖z‖^3 := by
  have hdef := analyticAt_chartDefect (p := p) ha h0
  have hord : chartDefect p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(3+1)) :=
    herr.trans (norm_pow_isBigO_of_le (by omega : 3+1 ≤ m+4))
  obtain ⟨C,hC,δ₀,hδ₀,hb⟩ := order_bound_on_ball (analytic_fderiv_order hdef hord)
  let D := ‖fderiv ℝ χ 0‖+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hDb : ∀ᶠ z in 𝓝 (0 : Plane), ‖fderiv ℝ χ z‖ < D :=
    ha.fderiv.continuousAt.norm.eventually_lt_const (by dsimp [D]; linarith)
  have hχt : Tendsto χ (𝓝 (0 : Plane)) (𝓝 0) := by simpa only [h0] using ha.continuousAt.tendsto
  have he : ∀ᶠ z in 𝓝 (0 : Plane),
      AnalyticAt ℝ χ z ∧ AnalyticAt ℝ localT (χ z) ∧
      AnalyticAt ℝ (chartDefect p χ) z ∧
      PreservesAreaForm (fderiv ℝ χ z) ∧ ‖fderiv ℝ χ z‖ ≤ D := by
    filter_upwards [ha.eventually_analyticAt, hχt.eventually analyticAt_localT.eventually_analyticAt,
      hdef.eventually_analyticAt, hω, hDb] with z hz ht hd hw hn
    exact ⟨hz,ht,hd,hw.2,hn.le⟩
  obtain ⟨δ₁,hδ₁,he₁⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨D,C,min δ₀ δ₁,hD,hC,lt_min hδ₀ hδ₁,?_⟩
  intro z hz
  have hh := he₁ (y := z) (by simpa only [dist_zero_right] using hz.trans_le (min_le_right _ _))
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,
    hb z (hz.trans_le (min_le_left _ _))⟩

end HYM034.Foundation.Construction
