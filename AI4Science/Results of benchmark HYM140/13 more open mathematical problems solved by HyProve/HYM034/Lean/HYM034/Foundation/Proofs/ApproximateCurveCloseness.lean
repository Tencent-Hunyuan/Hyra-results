module

public import HYM034.Foundation.Proofs.LinearCircleFourier
public import HYM034.Foundation.Proofs.ApproximateCurveData

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem RationalCurveData.Valid.derivative_coeff {d : RationalCurveData} {s ξ : ℝ}
    (hs : 0 ≤ s) (hd : d.Valid (s + 1) ξ) :
    d.va = fourierDerivativeCoeff 1 d.a ∧ d.vb = fourierDerivativeCoeff 1 d.b := by
  have ha := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hd.ha
  have hb := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hd.hb
  have hds := hd.mono (show s ≤ s + 1 by linarith)
  apply planeFourierSeries_injective hs hds.hva hds.hvb ha hb
    hd.hvar hd.hvbr (realFourierCoefficients_derivative hd.har 1)
    (realFourierCoefficients_derivative hd.hbr 1)
  intro x
  exact (hd.derivative x).unique
    (planeFourierSeries_hasDerivAt (by linarith : 0 < s + 1) hd.ha hd.hb x)

/-- Uniqueness of Fourier coefficients transports the analytic quadratic
remainder estimate to any coefficients representing the actual curve. -/
theorem analytic_curve_fourier_closeness {χ : Plane → Plane} {L : Plane →L[ℝ] Plane} {s : ℝ}
    (hs : 0 ≤ s) (haχ : AnalyticAt ℝ χ 0)
    (horder : (fun z => χ z - L z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      ∀ a b : ℤ → ℂ, WeightedFourierSummable s a → WeightedFourierSummable s b →
        RealFourierCoefficients a → RealFourierCoefficients b →
        (∀ x, planeFourierSeries a b x = χ (circlePoint r x)) →
        max (fourierNorm s (fun k => a k - linearCircleFirstCoeff L r k))
          (fourierNorm s (fun k => b k - linearCircleSecondCoeff L r k)) ≤ C * |r| ^ 2 := by
  obtain ⟨C, δ, hC, hδ, hb⟩ :=
    analytic_plane_circle_fourier_bound hs (haχ.sub (L.analyticAt 0)) horder
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro r hr a b ha hb' har hbr he
  obtain ⟨u, v, hu, hv, hur, hvr, huv, hn⟩ := hb r hr
  obtain ⟨hla, hlb⟩ := weightedFourierSummable_linearCircle L s r
  obtain ⟨hlar, hlbr⟩ := realFourierCoefficients_linearCircle L r
  obtain ⟨h₁, h₂⟩ := planeFourierSeries_injective hs
    (weightedFourierSummable_sub ha hla) (weightedFourierSummable_sub hb' hlb)
    hu hv (realFourierCoefficients_sub har hlar) (realFourierCoefficients_sub hbr hlbr)
    hur hvr (fun x => by
      rw [planeFourierSeries_sub hs ha hb' hla hlb, he, planeFourierSeries_linearCircle, huv]
      rfl)
  simpa only [h₁, h₂] using hn

theorem analytic_curve_tangent_closeness {χ : Plane → Plane} {L : Plane →L[ℝ] Plane} {s : ℝ}
    (hs : 0 ≤ s) (haχ : AnalyticAt ℝ χ 0)
    (horder : (fun z => χ z - L z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r ξ : ℝ, |r| < δ →
      ∀ d : RationalCurveData, d.Valid (s + 1) ξ →
        (∀ x, d.curve x = χ (circlePoint r x)) →
        max (fourierNorm s (fun k => d.va k - fourierDerivativeCoeff 1 (linearCircleFirstCoeff L r) k))
          (fourierNorm s (fun k => d.vb k - fourierDerivativeCoeff 1 (linearCircleSecondCoeff L r) k)) ≤
            C * |r| ^ 2 := by
  obtain ⟨C, δ, hC, hδ, hb⟩ :=
    analytic_curve_fourier_closeness (by linarith : 0 ≤ s + 1) haχ horder
  refine ⟨fourierDerivativeBound 1 1 * C, δ, mul_pos ?_ hC, hδ, ?_⟩
  · norm_num [fourierDerivativeBound, Real.pi_pos]
  intro r ξ hr d hd he
  have hn := hb r hr d.a d.b hd.ha hd.hb hd.har hd.hbr he
  obtain ⟨hda, hdb⟩ := hd.derivative_coeff hs
  obtain ⟨hla, hlb⟩ := weightedFourierSummable_linearCircle L (s + 1) r
  have h := fourier_derivative_norm_max (by norm_num : (0 : ℝ) < 1)
    (weightedFourierSummable_sub hd.ha hla) (weightedFourierSummable_sub hd.hb hlb) 1
  have heq (a b : ℤ → ℂ) : fourierDerivativeCoeff 1 (fun k => a k - b k) =
      (fun k => fourierDerivativeCoeff 1 a k - fourierDerivativeCoeff 1 b k) := by
    funext k
    simp only [fourierDerivativeCoeff, mul_sub]
  rw [hda, hdb]
  rw [heq, heq] at h
  exact h.trans (by
    calc
      _ ≤ fourierDerivativeBound 1 1 * (C * |r| ^ 2) := by
        apply mul_le_mul_of_nonneg_left hn
        dsimp [fourierDerivativeBound]
        positivity
      _ = _ := by ring)

end HYM034.Foundation.Construction
