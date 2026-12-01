module

public import HYM034.Foundation.Proofs.ActualInitialCurves
public import HYM034.Foundation.Proofs.InitialTangentGap

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Initial analytic curves with an actual invertible moving frame.
The remaining KAM hypotheses are the mean twist and the numerical
smallness conditions; those are not asserted by this theorem. -/
theorem actual_initial_frame (m : ℕ) :
    ∃ (s g : ℝ) (p : Polynomial ℝ) (χ : Plane → Plane) (C δ N : ℝ),
      0 < s ∧ 0 < g ∧ 0 < C ∧ 0 < δ ∧ 0 < N ∧
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = 81 / 35 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m+4))) ∧
      ∀ r ξ : ℝ, 0 < r → r < δ →
        actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ →
        ∃ d : RationalCurveData, d.Valid (s + 1) ξ ∧
          (∀ x, d.curve x = χ (circlePoint r x)) ∧
          max (fourierNorm (s + 1) d.a) (fourierNorm (s + 1) d.b) ≤ C * r ∧
          d.errorSize (s + 1) ≤ C * r ^ (m + 4) ∧
          max (fourierNorm (s + 1) (fun k => d.a k - linearCircleFirstCoeff thetaEquiv.symm r k))
            (fourierNorm (s + 1) (fun k => d.b k - linearCircleSecondCoeff thetaEquiv.symm r k)) ≤ C * r ^ 2 ∧
          max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N * r ∧
          g * r ^ 2 ≤ ellipseTangentMean r -
            fourierNorm s (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb) ∧
          (∀ x, planeFourierSeries d.va d.vb x ≠ 0) := by
  obtain ⟨s, g, hs, hg, hgap⟩ := ellipse_strip_gap
  obtain ⟨p, χ, C, δ, hp, hpd, hχ, hχ0, hω, hχj, herror, hC, hδ, hd⟩ :=
    actual_initial_curves m hs.le
  let B := fourierDerivativeBound 1 1
  let N := max (B * C)
    (B * (2 * ‖thetaEquiv.symm.toContinuousLinearMap‖ * Real.exp (s+1))) + 1
  have hB : 0 < B := by dsimp [B,fourierDerivativeBound]; positivity
  have hN : 0 < N := by
    dsimp [N]
    have h := le_max_left (B*C) (B*(2*‖thetaEquiv.symm.toContinuousLinearMap‖*Real.exp (s+1)))
    linarith [mul_pos hB hC]
  have hNd : B*C ≤ N := (le_max_left _ _).trans (by dsimp [N]; linarith)
  have hNl : B*(2*‖thetaEquiv.symm.toContinuousLinearMap‖*Real.exp (s+1)) ≤ N :=
    (le_max_right _ _).trans (by dsimp [N]; linarith)
  have hden : 0 < 8*N*C := by positivity
  refine ⟨s, g/2, p, χ, C, min δ (g/(8*N*C)), N,
    hs, half_pos hg, hC, lt_min hδ (div_pos hg hden), hN, hp, hpd, hχ, hχ0, hω, hχj, herror, ?_⟩
  intro r ξ hr hrδ hξ
  have hrδ₁ : |r| < δ := by
    rw [abs_of_pos hr]
    exact lt_of_lt_of_le hrδ (min_le_left _ _)
  obtain ⟨d, hv, he, hn, herr, hcl, htcl⟩ := hd r ξ hrδ₁ hξ
  rw [abs_of_pos hr] at hn herr hcl htcl
  have hsmall : 8*N*C*r ≤ g := by
    have h := lt_of_lt_of_le hrδ (min_le_right δ (g/(8*N*C)))
    have h' := (lt_div_iff₀ hden).mp h
    nlinarith
  obtain ⟨hV, hG⟩ := initial_curve_tangent_gap hs.le hr.le hC.le hN.le hv hn htcl
    hNd hNl (hgap r) hsmall
  have hpositive : 0 < ellipseTangentMean r := by
    dsimp [ellipseTangentMean]
    exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
      (sq_pos_of_pos hr)) (sq_pos_of_pos gamma_pos)
  have hsafe : fourierNorm s (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb) <
      ellipseTangentMean r := by
    have hgr : 0 < (g/2)*r^2 := mul_pos (half_pos hg) (sq_pos_of_pos hr)
    linarith
  have hvs := hv.mono (show s ≤ s+1 by linarith)
  have hnonzero := (tangentSquareInverse_properties hs.le hpositive hvs.hva hvs.hvb
    hv.hvar hv.hvbr hsafe).2.2.2.2
  exact ⟨d, hv, he, hn, herr, hcl, hV, hG, hnonzero⟩

end HYM034.Foundation.Construction
