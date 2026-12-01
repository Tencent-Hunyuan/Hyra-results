module

public import HYM034.Foundation.Proofs.RationalNormalImage
public import HYM034.Foundation.Proofs.RationalShear
public import HYM034.Foundation.Proofs.FourierBilinearDifference
public import HYM034.Foundation.Proofs.FourierTranslationAlgebra

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def rationalCurveShearCoeff (ξ c : ℝ) (ka kb va vb : ℤ → ℂ) : ℤ → ℂ :=
  rationalShearCoeff c ka kb va vb (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb)

theorem rationalCurveShearCoeff_properties {s c ξ : ℝ} {ka kb va vb : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (hka : WeightedFourierSummable s ka) (hkb : WeightedFourierSummable s kb)
    (hva : WeightedFourierSummable s va) (hvb : WeightedFourierSummable s vb)
    (hkar : RealFourierCoefficients ka) (hkbr : RealFourierCoefficients kb)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (hkW : fourierNorm s (localWFourier ka kb) ≤ 1 / 2)
    (hkQ : fourierNorm s (localQFourier ka kb) ≤ 1 / 2)
    (hden : fourierNorm s (tangentSquareRemainder c va vb) < c) :
    WeightedFourierSummable s (rationalCurveShearCoeff ξ c ka kb va vb) ∧
      RealFourierCoefficients (rationalCurveShearCoeff ξ c ka kb va vb) ∧
      (∀ x, realFourierSeries (rationalCurveShearCoeff ξ c ka kb va vb) x =
        reducedShear (rationalTDerivative (planeFourierSeries ka kb x))
          (planeFourierSeries va vb x) (planeFourierSeries va vb (x + ξ))) := by
  obtain ⟨hS, hSr, hval, _⟩ := rationalShearCoeff_properties hs hc hka hkb hva hvb
    (weightedFourierSummable_translate hva ξ) (weightedFourierSummable_translate hvb ξ)
    hkar hkbr hvar hvbr (realFourierCoefficients_translate hvar ξ)
    (realFourierCoefficients_translate hvbr ξ) hkW hkQ hden
    (by rw [fourierNorm_tangentSquareRemainder_translate ξ c hs hva hvb]; exact hden)
  refine ⟨hS, hSr, ?_⟩
  intro x
  simpa only [rationalCurveShearCoeff, planeFourierSeries_translate] using hval x

/-- Quantitative stability of the actual twist under a change of the base
curve and its tangent. Translation of the tangent introduces no norm loss. -/
theorem rational_shear_difference_bound {s c ξ δ N E H : ℝ}
    {ka kb la lb va vb wa wb : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hδ : 0 < δ) (hN : 0 ≤ N) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hka : WeightedFourierSummable s ka) (hkb : WeightedFourierSummable s kb)
    (hla : WeightedFourierSummable s la) (hlb : WeightedFourierSummable s lb)
    (hva : WeightedFourierSummable s va) (hvb : WeightedFourierSummable s vb)
    (hwa : WeightedFourierSummable s wa) (hwb : WeightedFourierSummable s wb)
    (hkar : RealFourierCoefficients ka) (hkbr : RealFourierCoefficients kb)
    (hlar : RealFourierCoefficients la) (hlbr : RealFourierCoefficients lb)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (hwar : RealFourierCoefficients wa) (hwbr : RealFourierCoefficients wb)
    (hkW : fourierNorm s (localWFourier ka kb) ≤ 1 / 2)
    (hlW : fourierNorm s (localWFourier la lb) ≤ 1 / 2)
    (hkQ : fourierNorm s (localQFourier ka kb) ≤ 1 / 2)
    (hlQ : fourierNorm s (localQFourier la lb) ≤ 1 / 2)
    (hvaN : fourierNorm s va ≤ N) (hvbN : fourierNorm s vb ≤ N)
    (hwaN : fourierNorm s wa ≤ N) (hwbN : fourierNorm s wb ≤ N)
    (hkaE : fourierNorm s (fun k => la k - ka k) ≤ E)
    (hkbE : fourierNorm s (fun k => lb k - kb k) ≤ E)
    (hvaH : fourierNorm s (fun k => wa k - va k) ≤ H)
    (hvbH : fourierNorm s (fun k => wb k - vb k) ≤ H)
    (hgap : δ ≤ c - fourierNorm s (tangentSquareRemainder c va vb))
    (hgap' : δ ≤ c - fourierNorm s (tangentSquareRemainder c wa wb)) :
    fourierNorm s (fun k => rationalCurveShearCoeff ξ c la lb wa wb k -
      rationalCurveShearCoeff ξ c ka kb va vb k) ≤
      2000 * (N * δ⁻¹) ^ 2 * E +
        160 * (N * δ⁻¹) * (δ⁻¹ + 4 * N ^ 2 * (δ⁻¹) ^ 2) * H := by
  let M := N * δ⁻¹
  let J := δ⁻¹ + 4 * N ^ 2 * (δ⁻¹) ^ 2
  let D := 40 * (J * H) + 1000 * E * M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hvden : fourierNorm s (tangentSquareRemainder c va vb) < c := by linarith
  have hwden : fourierNorm s (tangentSquareRemainder c wa wb) < c := by linarith
  obtain ⟨hn₁, hn₂, hn₁r, hn₂r, _⟩ := normalCoeff_properties hs hc hva hvb hvar hvbr hvden
  obtain ⟨hm₁, hm₂, hm₁r, hm₂r, _⟩ := normalCoeff_properties hs hc hwa hwb hwar hwbr hwden
  obtain ⟨hl₁, hl₂, _, _, _⟩ := localTLinearFourier_properties hs hka hkb hn₁ hn₂
    hkar hkbr hn₁r hn₂r (by linarith) (by linarith)
  obtain ⟨hl₃, hl₄, _, _, _⟩ := localTLinearFourier_properties hs hla hlb hm₁ hm₂
    hlar hlbr hm₁r hm₂r (by linarith) (by linarith)
  have hLn := (rational_linear_bound hs hka hkb hn₁ hn₂ hkar hkbr hkW hkQ).trans
    (mul_le_mul_of_nonneg_left
      (normalCoeff_uniform_bound hs hc hδ hva hvb hvar hvbr hvaN hvbN hgap) (by norm_num))
  have hLd := rational_normal_image_difference_bound hs hc hδ hN hE hH hka hkb hla hlb
    hva hvb hwa hwb hkar hkbr hlar hlbr hvar hvbr hwar hwbr hkW hlW hkQ hlQ
    hvaN hvbN hwaN hwbN hkaE hkbE hvaH hvbH hgap hgap'
  have htv₁ := weightedFourierSummable_translate hva ξ
  have htv₂ := weightedFourierSummable_translate hvb ξ
  have htw₁ := weightedFourierSummable_translate hwa ξ
  have htw₂ := weightedFourierSummable_translate hwb ξ
  have htv₁r := realFourierCoefficients_translate hvar ξ
  have htv₂r := realFourierCoefficients_translate hvbr ξ
  have htw₁r := realFourierCoefficients_translate hwar ξ
  have htw₂r := realFourierCoefficients_translate hwbr ξ
  have htvN : fourierNorm s (translateFourierCoeff ξ va) ≤ N := by simpa only [fourierNorm_translate] using hvaN
  have htvN' : fourierNorm s (translateFourierCoeff ξ vb) ≤ N := by simpa only [fourierNorm_translate] using hvbN
  have htwN : fourierNorm s (translateFourierCoeff ξ wa) ≤ N := by simpa only [fourierNorm_translate] using hwaN
  have htwN' : fourierNorm s (translateFourierCoeff ξ wb) ≤ N := by simpa only [fourierNorm_translate] using hwbN
  have htvGap : δ ≤ c - fourierNorm s (tangentSquareRemainder c
      (translateFourierCoeff ξ va) (translateFourierCoeff ξ vb)) := by
    rw [fourierNorm_tangentSquareRemainder_translate ξ c hs hva hvb]
    exact hgap
  have htwGap : δ ≤ c - fourierNorm s (tangentSquareRemainder c
      (translateFourierCoeff ξ wa) (translateFourierCoeff ξ wb)) := by
    rw [fourierNorm_tangentSquareRemainder_translate ξ c hs hwa hwb]
    exact hgap'
  obtain ⟨htn₁, htn₂, _, _, _⟩ := normalCoeff_properties hs hc htv₁ htv₂ htv₁r htv₂r (by linarith)
  obtain ⟨htm₁, htm₂, _, _, _⟩ := normalCoeff_properties hs hc htw₁ htw₂ htw₁r htw₂r (by linarith)
  have htnorm := normalCoeff_uniform_bound hs hc hδ htw₁ htw₂ htw₁r htw₂r htwN htwN' htwGap
  have htdiff := normalCoeff_difference_bound hs hc hδ hN hH htv₁ htv₂ htw₁ htw₂
    htv₁r htv₂r htw₁r htw₂r htvN htvN' htwN htwN'
    (by simpa only [fourierNorm_translate_difference] using hvaH)
    (by simpa only [fourierNorm_translate_difference] using hvbH) htvGap htwGap
  have hcross := fourier_cross_difference_bound hs hD (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) hM)
    hl₃ hl₄ htm₁ htm₂ hl₁ hl₂ htn₁ htn₂
    ((le_max_left _ _).trans hLn) ((le_max_right _ _).trans hLn)
    ((le_max_left _ _).trans htnorm) ((le_max_right _ _).trans htnorm)
    ((le_max_left _ _).trans hLd) ((le_max_right _ _).trans hLd)
    ((le_max_left _ _).trans htdiff) ((le_max_right _ _).trans htdiff)
  change fourierNorm s (fun k => rationalCurveShearCoeff ξ c la lb wa wb k -
    rationalCurveShearCoeff ξ c ka kb va vb k) ≤ 2 * (D * M + 40 * M * (J * H)) at hcross
  apply hcross.trans
  dsimp [D, M, J]
  ring_nf
  exact le_rfl

end HYM034.Foundation.Construction
