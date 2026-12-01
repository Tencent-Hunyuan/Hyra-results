module

public import HYM034.Foundation.Proofs.AnalyticCircleFourier
public import HYM034.Foundation.Proofs.NormalFormCircle
public import HYM034.Foundation.Proofs.RationalIterationData

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- A genuine approximate invariant curve, tangent, and defect, all in the
same analytic Fourier space. The error bound is uniform over every radius
and matching frequency in the chosen neighborhood. -/
theorem analytic_approximate_curve_data {χ : Plane → Plane} {p : Polynomial ℝ} {m : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (haχ : AnalyticAt ℝ χ 0) (hχ0 : χ 0 = 0)
    (hχ1 : χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 1))
    (herr : (fun z => localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r ξ : ℝ, |r| < δ →
      actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ →
      ∃ d : RationalCurveData, d.Valid s ξ ∧
        (∀ x, d.curve x = χ (circlePoint r x)) ∧
        max (fourierNorm s d.a) (fourierNorm s d.b) ≤ C * |r| ∧
        max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ fourierDerivativeBound 1 1 * (C * |r|) ∧
        d.errorSize s ≤ C * |r| ^ m := by
  let E := fun z => localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z)
  have haE : AnalyticAt ℝ E 0 := by
    have haT : AnalyticAt ℝ localT (χ 0) := by
      simpa only [hχ0] using analyticAt_localT
    have haN : AnalyticAt ℝ χ (rotationNormalForm (polynomialAngle p) 0) := by
      simpa only [rotationNormalForm_zero] using haχ
    apply AnalyticAt.sub
    · exact haT.comp haχ
    · exact haN.comp
        (analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) 0)
  have hs1 : 0 < s + 1 := by linarith
  obtain ⟨C, δ, hC, hδ, hc⟩ := analytic_plane_circle_fourier_bound hs1.le haχ hχ1
  obtain ⟨B, η, hB, hη, hb⟩ := analytic_plane_circle_fourier_bound hs haE herr
  refine ⟨max C B, min δ η, lt_max_of_lt_left hC, lt_min hδ hη, ?_⟩
  intro r ξ hr hξ
  obtain ⟨a, b, ha, hb', har, hbr, he, hnorm⟩ := hc r (lt_of_lt_of_le hr (min_le_left _ _))
  obtain ⟨ea, eb, hea, heb, hear, hebr, hee, henorm⟩ := hb r (lt_of_lt_of_le hr (min_le_right _ _))
  let d : RationalCurveData := ⟨a, b, fourierDerivativeCoeff 1 a, fourierDerivativeCoeff 1 b, ea, eb⟩
  have ha0 := weightedFourierSummable_mono (show s ≤ s + 1 by linarith) ha
  have hb0 := weightedFourierSummable_mono (show s ≤ s + 1 by linarith) hb'
  have hv : d.Valid s ξ := {
    ha := ha0
    hb := hb0
    hva := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) ha
    hvb := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hb'
    hea := hea
    heb := heb
    har := har
    hbr := hbr
    hvar := realFourierCoefficients_derivative har 1
    hvbr := realFourierCoefficients_derivative hbr 1
    hear := hear
    hebr := hebr
    derivative := planeFourierSeries_hasDerivAt hs1 ha hb'
    defect := by
      intro x
      change localT (planeFourierSeries a b x) - planeFourierSeries a b (x + ξ) = planeFourierSeries ea eb x
      rw [he, he, hee]
      dsimp [E]
      rw [rotationNormalForm_circlePoint p r x ξ hξ] }
  have hn : max (fourierNorm (s + 1) a) (fourierNorm (s + 1) b) ≤ max C B * |r| := by
    simpa only [pow_one] using hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left C B) (by positivity))
  refine ⟨d, hv, he, ?_, ?_, henorm.trans ?_⟩
  · exact (max_le_max (fourierNorm_mono (by linarith) ha) (fourierNorm_mono (by linarith) hb')).trans hn
  · exact (fourier_derivative_norm_max (by norm_num : (0 : ℝ) < 1) ha hb' 1).trans
      (mul_le_mul_of_nonneg_left hn (by dsimp [fourierDerivativeBound]; positivity))
  · exact mul_le_mul_of_nonneg_right (le_max_right C B) (by positivity)

end HYM034.Foundation.Construction
