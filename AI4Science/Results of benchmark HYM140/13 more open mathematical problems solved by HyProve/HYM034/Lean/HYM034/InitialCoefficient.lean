module

public import HYM034.InitialTwist
public import HYM034.ProjectedStep

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics MeasureTheory HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
open scoped Topology
namespace HYM034.KAM

theorem mean_norm (f : ℝ → ℝ) : ‖coeff f 0‖ = |∫ x in (0:ℝ)..1, f x| := by
  simp [coeff,unitRotation,intervalIntegral.integral_ofReal]

theorem initial_mean {F : Plane → Plane} (hF : AnalyticAt ℝ F 0)
    {p : Polynomial ℝ} {χ : Plane → Plane} {m : ℕ}
    (hp : 0 < deriv (polynomialAngle p) 0) (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0)
    (hω : ∀ᶠ z in 𝓝 (0:Plane), PreservesFormAt areaForm χ z)
    (herr : germDefect F p χ =O[𝓝 (0:Plane)] (fun z => ‖z‖^(m+4))) :
    ∃ η > 0, ∀ r ξ s : ℝ, 0 < r → r < η →
      actionFrequency p (r^2/2) = 2*Real.pi*ξ →
      ∀ d : RationalCurveData, Valid F d s ξ → (∀ x, d.curve x = χ (circlePoint r x)) →
      deriv (polynomialAngle p) 0/(8*Real.pi^2) ≤ ‖shearCoeff F ξ d.a d.b d.va d.vb 0‖ := by
  obtain ⟨a,ha',hmean⟩ := mean_twist hF hp ha h0 hω herr
  obtain ⟨b,hb,hlocal⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  refine ⟨min a b,lt_min ha' hb,?_⟩
  intro r ξ s hr hr' hξ d hd hcurve
  have hder (x : ℝ) : planeFourierSeries d.va d.vb x = chartCircleTangent χ r x := by
    have hχ : DifferentiableAt ℝ χ (circlePoint r x) := by
      apply (hlocal (y := circlePoint r x) ?_).differentiableAt
      rw [dist_zero_right]
      exact (norm_circlePoint_le r x).trans_lt (by simpa [abs_of_pos hr] using hr'.trans_le (min_le_right _ _))
    have h := hd.derivative x
    rw [funext hcurve] at h
    exact h.unique (chartCircleTangent_hasDerivAt hχ)
  have he : shearValue F ξ d.curve (planeFourierSeries d.va d.vb) = orbitShear F χ r ξ := by
    funext x
    simp only [shearValue,orbitShear,hcurve,hder]
  change _ ≤ ‖coeff (shearValue F ξ d.curve (planeFourierSeries d.va d.vb)) 0‖
  rw [he,mean_norm]
  exact hmean r ξ hr (hr'.trans_le (min_le_left _ _)) hξ

end HYM034.KAM
