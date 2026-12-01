module

public import HYM034.Foundation.Proofs.ActualMeanTwist
public import HYM034.Foundation.Proofs.FourierChartShear

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The nonzero mean is the zeroth coefficient used by the actual Newton
solver. The Fourier representation and physical moving frame are identified. -/
theorem actual_fourier_mean_twist {p : Polynomial ℝ} {χ : Plane → Plane} {m : ℕ}
    (hp : deriv (polynomialAngle p) 0 = 81/35)
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z)
    (herr : chartDefect p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(m+4))) :
    ∃ δ > 0, ∀ r ξ s c : ℝ, 0 < r → r < δ → 0 < s → 0 < c →
      actionFrequency p (r^2/2) = 2*Real.pi*ξ →
      ∀ d : RationalCurveData, d.Valid s ξ →
      (∀ x, d.curve x = χ (circlePoint r x)) →
      fourierNorm s (localWFourier d.a d.b) ≤ 1/2 →
      fourierNorm s (localQFourier d.a d.b) ≤ 1/2 →
      fourierNorm s (tangentSquareRemainder c d.va d.vb) < c →
      81/(280*Real.pi^2) ≤ ‖rationalCurveShearCoeff ξ c d.a d.b d.va d.vb 0‖ := by
  obtain ⟨δ₁,hδ₁,hm⟩ := actual_mean_twist hp ha h0 hω herr
  obtain ⟨δ₂,hδ₂,hlocal⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro r ξ s c hr hrδ hs hc hξ d hd he hw hq hden
  have hχ (x : ℝ) : DifferentiableAt ℝ χ (circlePoint r x) := by
    apply (hlocal (y := circlePoint r x) ?_).differentiableAt
    have hb := (norm_circlePoint_le r x).trans_lt
      (show |r| < δ₂ by simpa only [abs_of_pos hr] using hrδ.trans_le (min_le_right _ _))
    simpa only [dist_zero_right] using hb
  have hmean := hm r ξ hr (hrδ.trans_le (min_le_left _ _)) hξ
  have hS := (rationalCurveShearCoeff_properties (ξ := ξ) hs.le hc hd.ha hd.hb hd.hva hd.hvb
    hd.har hd.hbr hd.hvar hd.hvbr hw hq hden).1
  have hseq := funext (fourier_shear_eq_chart hs hc hd he hχ hw hq hden)
  rw [← hseq, integral_realFourierSeries hs hS] at hmean
  exact hmean.trans (Complex.abs_re_le_norm _)

end HYM034.Foundation.Construction
