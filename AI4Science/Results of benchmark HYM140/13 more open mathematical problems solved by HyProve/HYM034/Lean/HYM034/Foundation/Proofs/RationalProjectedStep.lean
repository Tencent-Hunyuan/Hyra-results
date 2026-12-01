module

public import HYM034.Foundation.Proofs.RationalNormalMean
public import HYM034.Foundation.Proofs.RationalNewtonStep
public import HYM034.Foundation.Proofs.RationalShearStability
public import HYM034.Foundation.Proofs.RationalDomainStability
public import HYM034.Foundation.Proofs.AnalyticFrameUniform
public import HYM034.Foundation.Proofs.ProjectedFourierSolution
public import HYM034.Foundation.Proofs.FourierReducedError

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def kamCorrectionBound (C δ : ℝ) (k : ℕ) (G L τ : ℝ) : ℝ :=
  4 * G ^ 2 * solverOperatorBound C δ k L τ

def kamErrorBound (C δ : ℝ) (k : ℕ) (G L τ : ℝ) : ℝ :=
  G * ((3 + 2 * L) * 8 * G ^ 2 * fourierDerivativeBound 1 (2 * δ) *
    solverOperatorBound C δ k L τ + fourierDerivativeBound 1 (2 * δ)) +
    500 * (kamCorrectionBound C δ k G L τ) ^ 2

/-- A complete analytic Newton correction for the actual rational map:
the correction, projected equation, quadratic mean obstruction, and Taylor
remainder are constructed here. This is a single step, not yet the assertion
that infinitely many steps satisfy the same hypotheses. -/
theorem rational_projected_newton_step {ξ C s δ c G L τ ε : ℝ} {k : ℕ}
    {ka kb va vb e₁ e₂ : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hc : 0 < c) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hka : WeightedFourierSummable (s + 2 * δ) ka)
    (hkb : WeightedFourierSummable (s + 2 * δ) kb)
    (hva : WeightedFourierSummable (s + 2 * δ) va)
    (hvb : WeightedFourierSummable (s + 2 * δ) vb)
    (he₁ : WeightedFourierSummable (s + 2 * δ) e₁)
    (he₂ : WeightedFourierSummable (s + 2 * δ) e₂)
    (hkar : RealFourierCoefficients ka) (hkbr : RealFourierCoefficients kb)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (he₁r : RealFourierCoefficients e₁) (he₂r : RealFourierCoefficients e₂)
    (hkW : fourierNorm (s + 2 * δ) (localWFourier ka kb) ≤ 1 / 4)
    (hkQ : fourierNorm (s + 2 * δ) (localQFourier ka kb) ≤ 1 / 4)
    (hden : fourierNorm (s + 2 * δ) (tangentSquareRemainder c va vb) < c)
    (hG : analyticFrameBound (s + 2 * δ) c va vb ≤ G)
    (hL : fourierNorm (s + 2 * δ) (rationalCurveShearCoeff ξ c ka kb va vb) ≤ L)
    (hmean : τ ≤ ‖rationalCurveShearCoeff ξ c ka kb va vb 0‖)
    (hderiv : ∀ x, HasDerivAt (planeFourierSeries ka kb) (planeFourierSeries va vb x) x)
    (herr : ∀ x, curveDefect localT (planeFourierSeries ka kb) ξ x = planeFourierSeries e₁ e₂ x)
    (hbound : max (fourierNorm (s + 2 * δ) e₁) (fourierNorm (s + 2 * δ) e₂) ≤ ε)
    (hsmall : 2 * G * fourierDerivativeBound 1 (2 * δ) * ε ≤ 1 / 2)
    (hsize : kamCorrectionBound C δ k G L τ * ε ≤ 1 / 28) :
    ∃ p q f g : ℤ → ℂ,
      WeightedFourierSummable s p ∧ WeightedFourierSummable s q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      WeightedFourierSummable s f ∧ WeightedFourierSummable s g ∧
      RealFourierCoefficients f ∧ RealFourierCoefficients g ∧
      max (fourierNorm s p) (fourierNorm s q) ≤ kamCorrectionBound C δ k G L τ * ε ∧
      (∀ x, planeFourierSeries f g x = curveDefect localT
        (planeFourierSeries (fun j => ka j + p j) (fun j => kb j + q j)) ξ x) ∧
      max (fourierNorm s f) (fourierNorm s g) ≤ kamErrorBound C δ k G L τ * ε ^ 2 := by
  let S := rationalCurveShearCoeff ξ c ka kb va vb
  let O := solverOperatorBound C δ k L τ
  let D := fourierDerivativeBound 1 (2 * δ)
  have hr : 0 < s + 2 * δ := by linarith
  have hle : s ≤ s + 2 * δ := by linarith
  have hG0 : 0 ≤ G := (analyticFrameBound_nonneg hden).trans hG
  have hL0 : 0 ≤ L := (fourierNorm_nonneg _ _).trans hL
  have hO : 0 ≤ O := by dsimp [O, solverOperatorBound, cohomologyBound]; positivity
  have hD : 0 ≤ D := by dsimp [D, fourierDerivativeBound]; positivity
  have hCor : 0 ≤ kamCorrectionBound C δ k G L τ := by
    dsimp [kamCorrectionBound]
    exact mul_nonneg (by positivity) hO
  have hkas := weightedFourierSummable_mono hle hka
  have hkbs := weightedFourierSummable_mono hle hkb
  have hvas := weightedFourierSummable_mono hle hva
  have hvbs := weightedFourierSummable_mono hle hvb
  have hdenS : fourierNorm s (tangentSquareRemainder c va vb) < c :=
    lt_of_le_of_lt (fourierNorm_mono hle (weightedFourierSummable_tangentSquareRemainder hr.le hva hvb c)) hden
  have hGS : analyticFrameBound s c va vb ≤ G :=
    (analyticFrameBound_mono hr.le hle hva hvb hden).trans hG
  have hGTr : analyticFrameBound (s + 2 * δ) c
      (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) ≤ G := by
    rw [analyticFrameBound_translate ξ c hr.le hva hvb]
    exact hG
  have hGSTr : analyticFrameBound s c (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) ≤ G := by
    rw [analyticFrameBound_translate ξ c hs.le hvas hvbs]
    exact hGS
  have hdenTr : fourierNorm (s + 2 * δ) (tangentSquareRemainder c
      (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb)) < c := by
    rw [fourierNorm_tangentSquareRemainder_translate ξ c hr.le hva hvb]
    exact hden
  have hdenSTr : fourierNorm s (tangentSquareRemainder c
      (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb)) < c := by
    rw [fourierNorm_tangentSquareRemainder_translate ξ c hs.le hvas hvbs]
    exact hdenS
  obtain ⟨hS, hSr, hSval⟩ := rationalCurveShearCoeff_properties hr.le hc hka hkb hva hvb
    hkar hkbr hvar hvbr (by linarith) (by linarith) hden
  let a := coordinatesFirstCoeff c (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) e₁ e₂
  let b := coordinatesSecondCoeff (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) e₁ e₂
  obtain ⟨ha, hb, har, hbr, hcv, hcn⟩ := coordinatesCoeff_properties hr.le hc
    (weightedFourierSummable_translate hva ξ) (weightedFourierSummable_translate hvb ξ) he₁ he₂
    (realFourierCoefficients_translate hvar ξ) (realFourierCoefficients_translate hvbr ξ) he₁r he₂r hdenTr
  have hcv' : ∀ x, frameCoordinates (planeFourierSeries va vb (x + ξ))
      (curveDefect localT (planeFourierSeries ka kb) ξ x) = planeFourierSeries a b x := by
    intro x
    have h := hcv x
    rw [planeFourierSeries_translate, ← herr x] at h
    exact h.symm
  have hab : max (fourierNorm (s + 2 * δ) a) (fourierNorm (s + 2 * δ) b) ≤ 2 * G * ε := by
    apply hcn.trans
    gcongr
    exact (fourierNorm_nonneg _ _).trans (le_max_left _ _)
  have habsum : fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) b ≤ 4 * G * ε := by
    have h₁ := (le_max_left _ _).trans hab
    have h₂ := (le_max_right _ _).trans hab
    linarith
  let u := triangularU ξ S a (zeroMeanCoeff b)
  let v := triangularV ξ S a (zeroMeanCoeff b)
  obtain ⟨hu, hv, hur, hvr, huv, heq⟩ := projected_fourier_solution hC hB hk hs hδ hτ hS ha hb hSr har hbr hL hmean
  have hU : max (fourierNorm s u) (fourierNorm s v) ≤ 4 * G * O * ε := by
    calc
      _ ≤ O * (fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) b) := huv
      _ ≤ O * (4 * G * ε) := mul_le_mul_of_nonneg_left habsum hO
      _ = _ := by ring
  let p := frameFirstCoeff c va vb u v
  let q := frameSecondCoeff c va vb u v
  obtain ⟨hp, hq, hpr, hqr, _, _, hphys⟩ := frameCoeff_properties hs.le hc hvas hvbs hu hv
    hvar hvbr hur hvr hdenS
  have hpq : max (fourierNorm s p) (fourierNorm s q) ≤ kamCorrectionBound C δ k G L τ * ε := by
    apply (frameCoeff_norm_max hs.le hc hvas hvbs hu hv hvar hvbr hur hvr hdenS).trans
    calc
      _ ≤ G * (4 * G * O * ε) := by
        gcongr
        exact (fourierNorm_nonneg _ _).trans (le_max_left _ _)
      _ = _ := by dsimp [kamCorrectionBound, O]; ring
  have hkWs : fourierNorm s (localWFourier ka kb) ≤ 1 / 4 :=
    (fourierNorm_mono hle (weightedFourierSummable_sub hkb hka)).trans hkW
  have hQcoeff := (localQFourier_properties hr.le hka hkb hkar hkbr (by linarith)).2.2.1
  have hkQs : fourierNorm s (localQFourier ka kb) ≤ 1 / 4 := (fourierNorm_mono hle hQcoeff).trans hkQ
  have hpSmall : fourierNorm s p ≤ kamCorrectionBound C δ k G L τ * ε := (le_max_left _ _).trans hpq
  have hqSmall : fourierNorm s q ≤ kamCorrectionBound C δ k G L τ * ε := (le_max_right _ _).trans hpq
  obtain ⟨hnW, hnQ⟩ := rational_domain_stability hs.le (mul_nonneg hCor hε) hkas hkbs
    (weightedFourierSummable_add hkas hp) (weightedFourierSummable_add hkbs hq) hkar hkbr
    (realFourierCoefficients_add hkar hpr) (realFourierCoefficients_add hkbr hqr)
    (by simpa only [add_sub_cancel_left] using hpSmall) (by simpa only [add_sub_cancel_left] using hqSmall)
    (by linarith) (by linarith)
  have hF := rational_derivative_on_curve hr.le hka hkb hkar hkbr (by linarith) (by linarith)
  obtain ⟨da, db, hda, hdb, hdar, hdbr, hdval, hdn⟩ := fourier_reduced_error_bound hs
    (by linarith : 0 < 2 * δ) hc he₁ he₂ he₁r he₂r
    (weightedFourierSummable_translate hvas ξ) (weightedFourierSummable_translate hvbs ξ)
    (realFourierCoefficients_translate hvar ξ) (realFourierCoefficients_translate hvbr ξ) hdenSTr
    hF hderiv (fun x => (planeFourierSeries_translate ξ va vb x).symm) herr
  have hdN : max (fourierNorm s da) (fourierNorm s db) ≤ 2 * G * D * ε := by
    apply hdn.trans
    gcongr
    exact (fourierNorm_nonneg _ _).trans (le_max_left _ _)
  have hdaSmall : fourierNorm s da ≤ 1 / 2 :=
    (le_max_left _ _).trans (hdN.trans hsmall)
  have hres : ∀ x, triangularResidual (curveDefect localT (planeFourierSeries ka kb) ξ x)
      (planeFourierSeries va vb (x + ξ)) (realFourierSeries S x)
      (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ)) = (0, (b 0).re) := by
    intro x
    simpa only [triangularResidual, hcv'] using heq x
  have hm : |(b 0).re| ≤ D * ε ^ 2 :=
    rational_normal_mean_bound hs (by linarith : 0 < 2 * δ) hka hkb hva hvb he₁ he₂
      hkar hkbr hvar hvbr he₁r he₂r (by linarith) (by linarith) hderiv herr hbound
  obtain ⟨f, g, hf, hg, hfr, hgr, hnew, hnewN⟩ := rational_newton_step hs.le hc
    (weightedFourierSummable_mono hle hS) hda hdb hu hv hkas hkbs hvas hvbs
    (weightedFourierSummable_translate hvas ξ) (weightedFourierSummable_translate hvbs ξ)
    hSr hdar hdbr hur hvr hkar hkbr hvar hvbr
    (realFourierCoefficients_translate hvar ξ) (realFourierCoefficients_translate hvbr ξ)
    hdaSmall hdenS hdenSTr (by linarith) (by linarith) hnW hnQ
    (fun x => (planeFourierSeries_translate ξ va vb x).symm) hdval (fun x => (hSval x).symm) hres
  refine ⟨p, q, f, g, hp, hq, hpr, hqr, hf, hg, hfr, hgr, hpq, ?_, ?_⟩
  · intro x
    rw [hnew x]
    congr 2
    funext t
    rw [planeFourierSeries_add hs.le hkas hkbs hp hq, hphys t]
  · have hSn : fourierNorm s S ≤ L := (fourierNorm_mono hle hS).trans hL
    have hg₁ : 0 ≤ analyticFrameBound s c va vb := analyticFrameBound_nonneg hdenS
    have hg₂ : 0 ≤ analyticFrameBound s c (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) :=
      analyticFrameBound_nonneg hdenSTr
    have hu₀ : 0 ≤ max (fourierNorm s u) (fourierNorm s v) := (fourierNorm_nonneg _ _).trans (le_max_left _ _)
    have hd₀ : 0 ≤ max (fourierNorm s da) (fourierNorm s db) := (fourierNorm_nonneg _ _).trans (le_max_left _ _)
    have hSn0 : 0 ≤ fourierNorm s S := fourierNorm_nonneg _ _
    have hbrace : 0 ≤ (3 + 2 * fourierNorm s S) *
        max (fourierNorm s da) (fourierNorm s db) *
        max (fourierNorm s u) (fourierNorm s v) + |(b 0).re| := by positivity
    apply hnewN.trans
    calc
      _ ≤ G * ((3 + 2 * L) * (2 * G * D * ε) * (4 * G * O * ε) + D * ε ^ 2) +
          500 * (G * (4 * G * O * ε)) ^ 2 := by
        gcongr
      _ = _ := by dsimp [kamErrorBound, kamCorrectionBound, D, O]; ring

end HYM034.Foundation.Construction
