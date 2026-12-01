module

public import HYM034.Foundation.Proofs.RationalLinearJoint
public import HYM034.Foundation.Proofs.FourierNormalStability

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem normalCoeff_uniform_bound {s c δ N : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hδ : 0 < δ)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (haN : fourierNorm s a ≤ N) (hbN : fourierNorm s b ≤ N)
    (hgap : δ ≤ c - fourierNorm s (tangentSquareRemainder c a b)) :
    max (fourierNorm s (normalFirstCoeff c a b)) (fourierNorm s (normalSecondCoeff c a b)) ≤
      N * δ⁻¹ := by
  have hden : fourierNorm s (tangentSquareRemainder c a b) < c := by linarith
  obtain ⟨_, _, _, _, hn₁, hn₂, _⟩ := normalCoeff_properties hs hc ha hb har hbr hden
  have hI : (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hgap
  have hN : 0 ≤ N := (fourierNorm_nonneg _ _).trans haN
  apply max_le
  · apply hn₁.trans
    calc
      _ ≤ N * (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ :=
        mul_le_mul_of_nonneg_right hbN (inv_nonneg.mpr (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_left hI hN
  · apply hn₂.trans
    calc
      _ ≤ N * (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ :=
        mul_le_mul_of_nonneg_right haN (inv_nonneg.mpr (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_left hI hN

theorem rational_normal_image_difference_bound {s c δ N E H : ℝ}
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
    max (fourierNorm s (fun k =>
        localTLinearFourier la lb (normalFirstCoeff c wa wb) (normalSecondCoeff c wa wb) k -
        localTLinearFourier ka kb (normalFirstCoeff c va vb) (normalSecondCoeff c va vb) k))
      (fourierNorm s (fun k =>
        localQLinearFourier la lb (normalFirstCoeff c wa wb) (normalSecondCoeff c wa wb) k -
        localQLinearFourier ka kb (normalFirstCoeff c va vb) (normalSecondCoeff c va vb) k)) ≤
      40 * ((δ⁻¹ + 4 * N ^ 2 * (δ⁻¹) ^ 2) * H) + 1000 * E * (N * δ⁻¹) := by
  obtain ⟨hn₁, hn₂, hn₁r, hn₂r, _⟩ := normalCoeff_properties hs hc hva hvb hvar hvbr (by linarith)
  obtain ⟨hm₁, hm₂, hm₁r, hm₂r, _⟩ := normalCoeff_properties hs hc hwa hwb hwar hwbr (by linarith)
  have hdiff := normalCoeff_difference_bound hs hc hδ hN hH hva hvb hwa hwb hvar hvbr hwar hwbr
    hvaN hvbN hwaN hwbN hvaH hvbH hgap hgap'
  have hbound := normalCoeff_uniform_bound hs hc hδ hva hvb hvar hvbr hvaN hvbN hgap
  have hbase : max (fourierNorm s (fun k => la k - ka k))
      (fourierNorm s (fun k => lb k - kb k)) ≤ E := max_le hkaE hkbE
  have h := rational_linear_joint_difference_bound hs hka hkb hla hlb hm₁ hm₂ hn₁ hn₂
    hkar hkbr hlar hlbr hm₁r hm₂r hn₁r hn₂r hkW hlW hkQ hlQ
  apply h.trans
  apply add_le_add (mul_le_mul_of_nonneg_left hdiff (by norm_num))
  have hn0 : 0 ≤ max (fourierNorm s (normalFirstCoeff c va vb))
      (fourierNorm s (normalSecondCoeff c va vb)) :=
    (fourierNorm_nonneg _ _).trans (le_max_left _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hbase (by norm_num)) hbound hn0 (by positivity)

end HYM034.Foundation.Construction
