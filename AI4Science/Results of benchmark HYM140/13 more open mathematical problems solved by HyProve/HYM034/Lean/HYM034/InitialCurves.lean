module

public import HYM034.CurveData
public import HYM034.Frequencies
public import HYM034.Foundation.Proofs.ApproximateCurveCloseness

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.KAM

theorem approximate_curve_data {F : Plane → Plane} (hF : AnalyticAt ℝ F 0) {χ : Plane → Plane} {p : Polynomial ℝ} {m : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (haχ : AnalyticAt ℝ χ 0) (hχ0 : χ 0 = 0)
    (hχ1 : χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 1))
    (herr : (fun z => F (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ m)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r ξ : ℝ, |r| < δ →
      actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ →
      ∃ d : RationalCurveData, Valid F d s ξ ∧
        (∀ x, d.curve x = χ (circlePoint r x)) ∧
        max (fourierNorm s d.a) (fourierNorm s d.b) ≤ C * |r| ∧
        max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ fourierDerivativeBound 1 1 * (C * |r|) ∧
        d.errorSize s ≤ C * |r| ^ m := by
  let E := fun z => F (χ z) - χ (rotationNormalForm (polynomialAngle p) z)
  have haE : AnalyticAt ℝ E 0 := by
    have haT : AnalyticAt ℝ F (χ 0) := by
      simpa only [hχ0] using hF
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
  have hv : Valid F d s ξ := {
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
      change F (planeFourierSeries a b x) - planeFourierSeries a b (x + ξ) = planeFourierSeries ea eb x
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


theorem Valid.derivative_coeff {F : Plane → Plane} {d : RationalCurveData} {s ξ : ℝ}
    (hs : 0 ≤ s) (hd : Valid F d (s + 1) ξ) :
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


theorem tangent_closeness {F : Plane → Plane} {χ : Plane → Plane} {L : Plane →L[ℝ] Plane} {s : ℝ}
    (hs : 0 ≤ s) (haχ : AnalyticAt ℝ χ 0)
    (horder : (fun z => χ z - L z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r ξ : ℝ, |r| < δ →
      ∀ d : RationalCurveData, Valid F d (s + 1) ξ →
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


theorem initial_curves {α : ℝ} (hα : 0 < α) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (p : Polynomial ℝ) (χ : Plane → Plane) (C δ : ℝ),
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = HYM034.twist α/(Weighted.quadraticCoeff α)^2 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => Weighted.scaled α (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m+4))) ∧
      0 < C ∧ 0 < δ ∧ ∀ r ξ : ℝ, |r| < δ →
        actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ →
        ∃ d : RationalCurveData, Valid (Weighted.scaled α) d (s + 1) ξ ∧
          (∀ x, d.curve x = χ (circlePoint r x)) ∧
          max (fourierNorm (s + 1) d.a) (fourierNorm (s + 1) d.b) ≤ C * |r| ∧
          d.errorSize (s + 1) ≤ C * |r| ^ (m + 4) ∧
          max (fourierNorm (s + 1) (fun k => d.a k - linearCircleFirstCoeff thetaEquiv.symm r k))
            (fourierNorm (s + 1) (fun k => d.b k - linearCircleSecondCoeff thetaEquiv.symm r k)) ≤ C * |r| ^ 2 ∧
          max (fourierNorm s (fun k => d.va k - fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r) k))
            (fourierNorm s (fun k => d.vb k - fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r) k)) ≤
              C * |r| ^ 2 := by
  obtain ⟨p, χ, hp, hd, ha, h0, hω, hjet, herr⟩ := Weighted.physical_normal_chart hα m
  have hχ1 : χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 1) := by
    have hj := hjet.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ 2))
    have hl := (thetaEquiv.symm.isBigO_comp (fun z : Plane => z) (𝓝 0)).norm_right
    have h := hj.add (by simpa only [pow_one] using hl)
    convert h using 1
    funext z
    simp
  obtain ⟨A, δ₁, hA, hδ₁, hdata⟩ :=
    approximate_curve_data (Weighted.analyticAt_scaled α) (by linarith : 0 ≤ s + 1) ha h0 hχ1 herr
  obtain ⟨B, δ₂, hB, hδ₂, hclose⟩ :=
    analytic_curve_fourier_closeness (L := thetaEquiv.symm.toContinuousLinearMap)
      (by linarith : 0 ≤ s + 1) ha hjet
  obtain ⟨D, δ₃, hD, hδ₃, htangent⟩ :=
    tangent_closeness (F := Weighted.scaled α) (L := thetaEquiv.symm.toContinuousLinearMap) hs ha hjet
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

end HYM034.KAM
