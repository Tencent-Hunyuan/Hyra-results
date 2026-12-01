module

public import HYM034.MeanObstruction
public import HYM034.NewtonEstimate

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
namespace HYM034.KAM

def shearCoeff (F : Plane → Plane) (ξ : ℝ) (ka kb va vb : ℤ → ℂ) :=
  coeff (shearValue F ξ (planeFourierSeries ka kb) (planeFourierSeries va vb))

/-- Solve the two cohomological equations and control the corrected defect in a smaller strip. -/
theorem projected_newton_step {F : Plane → Plane} {R M : ℝ} (model : MapBounds F R M) {ξ C s δ c G L τ ε : ℝ} {k : ℕ}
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
    (hK : max (fourierNorm (s+2*δ) ka) (fourierNorm (s+2*δ) kb) ≤ R/2)
    (hden : fourierNorm (s + 2 * δ) (tangentSquareRemainder c va vb) < c)
    (hG : analyticFrameBound (s + 2 * δ) c va vb ≤ G)
    (hL : fourierNorm (s + 2 * δ) (shearCoeff F ξ ka kb va vb) ≤ L)
    (hmean : τ ≤ ‖shearCoeff F ξ ka kb va vb 0‖)
    (hderiv : ∀ x, HasDerivAt (planeFourierSeries ka kb) (planeFourierSeries va vb x) x)
    (herr : ∀ x, curveDefect F (planeFourierSeries ka kb) ξ x = planeFourierSeries e₁ e₂ x)
    (hbound : max (fourierNorm (s + 2 * δ) e₁) (fourierNorm (s + 2 * δ) e₂) ≤ ε)
    (hsmall : 2 * G * fourierDerivativeBound 1 (2 * δ) * ε ≤ 1 / 2)
    (hsize : kamCorrectionBound C δ k G L τ * ε ≤ R/2) :
    ∃ p q f g : ℤ → ℂ,
      WeightedFourierSummable s p ∧ WeightedFourierSummable s q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      WeightedFourierSummable s f ∧ WeightedFourierSummable s g ∧
      RealFourierCoefficients f ∧ RealFourierCoefficients g ∧
      max (fourierNorm s p) (fourierNorm s q) ≤ kamCorrectionBound C δ k G L τ * ε ∧
      (∀ x, planeFourierSeries f g x = curveDefect F
        (planeFourierSeries (fun j => ka j + p j) (fun j => kb j + q j)) ξ x) ∧
      max (fourierNorm s f) (fourierNorm s g) ≤ (1+M) * kamErrorBound C δ k G L τ * ε ^ 2 := by
  let S := shearCoeff F ξ ka kb va vb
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
  have hX := curve_bound_of_coeffs hka hkb hkar hkbr hK
  have hXR := hX.mono (by linarith [model.hr] : R/2 ≤ R)
  have hN := moving_normal_bound hr.le hc hva hvb hvar hvbr hden hG
  obtain ⟨hS,hSr,hSval,_⟩ := (shear_bound (ξ := ξ) model hr.le hXR hN).canonical hr.le
  change WeightedFourierSummable (s+2*δ) S at hS
  change RealFourierCoefficients S at hSr
  change ∀ x, realFourierSeries S x = reducedShear (fderiv ℝ F (planeFourierSeries ka kb x))
    (planeFourierSeries va vb x) (planeFourierSeries va vb (x+ξ)) at hSval
  let a := coordinatesFirstCoeff c (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) e₁ e₂
  let b := coordinatesSecondCoeff (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb) e₁ e₂
  obtain ⟨ha, hb, har, hbr, hcv, hcn⟩ := coordinatesCoeff_properties hr.le hc
    (weightedFourierSummable_translate hva ξ) (weightedFourierSummable_translate hvb ξ) he₁ he₂
    (realFourierCoefficients_translate hvar ξ) (realFourierCoefficients_translate hvbr ξ) he₁r he₂r hdenTr
  have hcv' : ∀ x, frameCoordinates (planeFourierSeries va vb (x + ξ))
      (curveDefect F (planeFourierSeries ka kb) ξ x) = planeFourierSeries a b x := by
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
  have hKs : max (fourierNorm s ka) (fourierNorm s kb) ≤ R/2 :=
    (max_le_max (fourierNorm_mono hle hka) (fourierNorm_mono hle hkb)).trans hK
  have hXsm := curve_bound_of_coeffs hkas hkbs hkar hkbr hKs
  have hpqs := curve_bound_of_coeffs hp hq hpr hqr (hpq.trans hsize)
  rw [funext hphys] at hpqs
  have hY := curve_bound_add hs.le hXsm hpqs
  rw [show R/2+R/2=R by ring] at hY
  have hF (x : ℝ) := (model.area _ (hXR.norm_le hr.le x)).1.hasFDerivAt
  obtain ⟨P,hP₀⟩ := model.primitive
  have hP (x : ℝ) := hP₀ _ (hXR.norm_le hr.le x)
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
  have hres : ∀ x, triangularResidual (curveDefect F (planeFourierSeries ka kb) ξ x)
      (planeFourierSeries va vb (x + ξ)) (realFourierSeries S x)
      (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ)) = (0, (b 0).re) := by
    intro x
    simpa only [triangularResidual, hcv'] using heq x
  have hm : |(b 0).re| ≤ D * ε ^ 2 :=
    normal_mean_bound hs (by linarith : 0 < 2 * δ) hva hvb he₁ he₂
      hvar hvbr he₁r he₂r hF hP hderiv herr hbound
  obtain ⟨f, g, hf, hg, hfr, hgr, hnew, hnewN⟩ := newton_estimate model hs hc
    (weightedFourierSummable_mono hle hS) hda hdb hu hv hkas hkbs hvas hvbs
    (weightedFourierSummable_translate hvas ξ) (weightedFourierSummable_translate hvbs ξ)
    hSr hdar hdbr hur hvr hkar hkbr hvar hvbr
    (realFourierCoefficients_translate hvar ξ) (realFourierCoefficients_translate hvbr ξ)
    hdaSmall hdenS hdenSTr (hKs.trans (by linarith [model.hr])) hY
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
          4*M * (G * (4 * G * O * ε)) ^ 2 := by
        have hM := model.hM
        gcongr
      _ ≤ (1+M) * (G * ((3 + 2 * L) * (2 * G * D * ε) * (4 * G * O * ε) + D * ε ^ 2) +
            500 * (G * (4 * G * O * ε)) ^ 2) := by
        conv_rhs => rw [mul_add, ← mul_assoc (1+M) 500]
        apply add_le_add
        · exact le_mul_of_one_le_left (by positivity) (by linarith [model.hM])
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith [model.hM]
      _ = _ := by dsimp [kamErrorBound,kamCorrectionBound,D,O]; ring

end HYM034.KAM
