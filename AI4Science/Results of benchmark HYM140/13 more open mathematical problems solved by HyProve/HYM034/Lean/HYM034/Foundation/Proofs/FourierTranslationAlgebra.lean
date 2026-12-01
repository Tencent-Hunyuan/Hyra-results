module

public import HYM034.Foundation.Proofs.FourierTranslation
public import HYM034.Foundation.Proofs.FourierUniqueness

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem complexFourierSeries_translate_real (ξ : ℝ) (a : ℤ → ℂ) (x : ℝ) :
    complexFourierSeries (translateFourierCoeff ξ a) x =
      complexFourierSeries a (x + ξ : ℝ) := by
  simpa only [complexFourierSeries_real] using fourierSeries_translate ξ a x

theorem translateFourierCoeff_sub (ξ : ℝ) (a b : ℤ → ℂ) :
    (fun k => translateFourierCoeff ξ a k - translateFourierCoeff ξ b k) =
      translateFourierCoeff ξ (fun k => a k - b k) := by
  funext k
  simp only [translateFourierCoeff, sub_mul]

theorem fourierNorm_translate_difference (s ξ : ℝ) (a b : ℤ → ℂ) :
    fourierNorm s (fun k => translateFourierCoeff ξ a k - translateFourierCoeff ξ b k) =
      fourierNorm s (fun k => a k - b k) := by
  rw [translateFourierCoeff_sub, fourierNorm_translate]

theorem translateFourierCoeff_convolution {s : ℝ} (ξ : ℝ) {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierConvolution (translateFourierCoeff ξ a) (translateFourierCoeff ξ b) =
      translateFourierCoeff ξ (fourierConvolution a b) := by
  apply complexFourierSeries_injective hs
    (weightedFourierSummable_convolution hs (weightedFourierSummable_translate ha ξ)
      (weightedFourierSummable_translate hb ξ))
    (weightedFourierSummable_translate (weightedFourierSummable_convolution hs ha hb) ξ)
  intro x
  rw [complexFourierSeries_convolution (weightedFourierSummable_translate ha ξ)
      (weightedFourierSummable_translate hb ξ) (by simpa using hs),
    complexFourierSeries_translate_real, complexFourierSeries_translate_real,
    complexFourierSeries_translate_real,
    complexFourierSeries_convolution ha hb (by simpa using hs)]

theorem tangentSquareRemainder_translate {s : ℝ} (ξ c : ℝ) {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    tangentSquareRemainder c (translateFourierCoeff ξ a) (translateFourierCoeff ξ b) =
      translateFourierCoeff ξ (tangentSquareRemainder c a b) := by
  unfold tangentSquareRemainder tangentSquareCoeff
  rw [translateFourierCoeff_convolution ξ hs ha ha, translateFourierCoeff_convolution ξ hs hb hb]
  funext k
  by_cases hk : k = 0
  · subst k
    simp [translateFourierCoeff, unitRotation]
  · simp only [translateFourierCoeff, constantFourierCoeff, hk, ite_false]
    ring

theorem fourierNorm_tangentSquareRemainder_translate {s : ℝ} (ξ c : ℝ) {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierNorm s (tangentSquareRemainder c (translateFourierCoeff ξ a) (translateFourierCoeff ξ b)) =
      fourierNorm s (tangentSquareRemainder c a b) := by
  rw [tangentSquareRemainder_translate ξ c hs ha hb, fourierNorm_translate]

end HYM034.Foundation.Construction
