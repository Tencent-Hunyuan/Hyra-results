module

public import HYM034.Foundation.Proofs.NormalFormShear

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

def normalCircleShear (p : Polynomial ℝ) (r : ℝ) : ℝ :=
  -deriv (polynomialAngle p) (r^2) / (2*Real.pi^2)

theorem continuous_normalCircleShear (p : Polynomial ℝ) :
    Continuous (normalCircleShear p) := by
  have he (t : ℝ) : deriv (polynomialAngle p) t = p.derivative.eval t := (p.hasDerivAt t).deriv
  unfold normalCircleShear
  simp_rw [he]
  fun_prop

theorem normalCircleShear_at_zero {p : Polynomial ℝ}
    (h : deriv (polynomialAngle p) 0 = 81/35) :
    normalCircleShear p 0 = -81/(70*Real.pi^2) := by
  simp only [normalCircleShear, zero_pow (by norm_num : 2 ≠ 0), h]
  ring

theorem normalCircleShear_bounded_away_zero {p : Polynomial ℝ}
    (h : deriv (polynomialAngle p) 0 = 81/35) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      81/(140*Real.pi^2) ≤ |normalCircleShear p r| := by
  have hpos : 0 < (81/(70*Real.pi^2) : ℝ) := by positivity
  have he : ∀ᶠ r : ℝ in 𝓝 0, 81/(140*Real.pi^2) < |normalCircleShear p r| := by
    apply (continuous_normalCircleShear p).abs.continuousAt.tendsto.eventually
    apply lt_mem_nhds
    rw [normalCircleShear_at_zero h]
    have hn : |(-81/(70*Real.pi^2) : ℝ)| = 81/(70*Real.pi^2) := by
      rw [neg_div, abs_neg, abs_of_pos hpos]
    rw [hn]
    have hh : (81/(140*Real.pi^2) : ℝ) = (81/(70*Real.pi^2))/2 := by ring
    rw [hh]
    exact half_lt_self hpos
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ,hδ,fun r hr => (hh ?_).le⟩
  simpa only [Real.dist_eq, sub_zero] using hr

end HYM034.Foundation.Construction
