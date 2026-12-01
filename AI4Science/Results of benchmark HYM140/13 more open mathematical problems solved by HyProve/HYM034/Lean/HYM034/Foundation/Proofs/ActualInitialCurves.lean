module

public import HYM034.Foundation.Proofs.PhysicalNormalChart
public import HYM034.Foundation.Proofs.ApproximateCurveCloseness

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Actual initial Fourier data for the rational map, obtained from its
finite normal form. The order is arbitrary; all estimates hold uniformly
for every sufficiently small radius with its matching frequency. -/
theorem actual_initial_curves (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (p : Polynomial ℝ) (χ : Plane → Plane) (C δ : ℝ),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = 81 / 35 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m+4))) ∧
      0 < C ∧ 0 < δ ∧ ∀ r ξ : ℝ, |r| < δ →
        actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ →
        ∃ d : RationalCurveData, d.Valid (s + 1) ξ ∧
          (∀ x, d.curve x = χ (circlePoint r x)) ∧
          max (fourierNorm (s + 1) d.a) (fourierNorm (s + 1) d.b) ≤ C * |r| ∧
          d.errorSize (s + 1) ≤ C * |r| ^ (m + 4) ∧
          max (fourierNorm (s + 1) (fun k => d.a k - linearCircleFirstCoeff thetaEquiv.symm r k))
            (fourierNorm (s + 1) (fun k => d.b k - linearCircleSecondCoeff thetaEquiv.symm r k)) ≤ C * |r| ^ 2 ∧
          max (fourierNorm s (fun k => d.va k - fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r) k))
            (fourierNorm s (fun k => d.vb k - fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r) k)) ≤
              C * |r| ^ 2 := by
  obtain ⟨p, χ, hp, hd, ha, h0, hω, hjet, herr⟩ := actual_physical_normal_chart m
  have hχ1 : χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 1) := by
    have hj := hjet.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ 2))
    have hl := (thetaEquiv.symm.isBigO_comp (fun z : Plane => z) (𝓝 0)).norm_right
    have h := hj.add (by simpa only [pow_one] using hl)
    convert h using 1
    funext z
    simp
  obtain ⟨A, δ₁, hA, hδ₁, hdata⟩ :=
    analytic_approximate_curve_data (by linarith : 0 ≤ s + 1) ha h0 hχ1 herr
  obtain ⟨B, δ₂, hB, hδ₂, hclose⟩ :=
    analytic_curve_fourier_closeness (L := thetaEquiv.symm.toContinuousLinearMap)
      (by linarith : 0 ≤ s + 1) ha hjet
  obtain ⟨D, δ₃, hD, hδ₃, htangent⟩ :=
    analytic_curve_tangent_closeness (L := thetaEquiv.symm.toContinuousLinearMap) hs ha hjet
  let C := max A (max B D)
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨p, χ, C, min δ₁ (min δ₂ δ₃), hp, hd, ha, h0, hω, hjet, herr,
    hA.trans_le hAC, lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro r ξ hr hξ
  have hr₁ := lt_of_lt_of_le hr (min_le_left δ₁ (min δ₂ δ₃))
  have hr₂ := lt_of_lt_of_le hr ((min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃))
  have hr₃ := lt_of_lt_of_le hr ((min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃))
  obtain ⟨d, hv, he, hn, _, he₀⟩ := hdata r ξ hr₁ hξ
  refine ⟨d, hv, he, hn.trans ?_, he₀.trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hAC (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right hAC (by positivity)
  · exact (hclose r hr₂ d.a d.b hv.ha hv.hb hv.har hv.hbr he).trans
      (mul_le_mul_of_nonneg_right hBC (by positivity))
  · exact (htangent r ξ hr₃ d hv he).trans
      (mul_le_mul_of_nonneg_right hDC (by positivity))

end HYM034.Foundation.Construction
