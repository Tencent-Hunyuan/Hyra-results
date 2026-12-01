module

public import HYM034.Foundation.Proofs.AnalyticFrameControl
public import HYM034.Foundation.Proofs.FourierTranslationAlgebra

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem analyticFrameBound_nonneg {s c : ℝ} {a b : ℤ → ℂ}
    (hden : fourierNorm s (tangentSquareRemainder c a b) < c) :
    0 ≤ analyticFrameBound s c a b := by
  have hN : 0 ≤ max (fourierNorm s a) (fourierNorm s b) :=
    (fourierNorm_nonneg s a).trans (le_max_left _ _)
  have hI : 0 ≤ (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hden).le
  unfold analyticFrameBound
  positivity

theorem analyticFrameBound_mono {s t c : ℝ} {a b : ℤ → ℂ}
    (ht : 0 ≤ t) (hst : s ≤ t)
    (ha : WeightedFourierSummable t a) (hb : WeightedFourierSummable t b)
    (hden : fourierNorm t (tangentSquareRemainder c a b) < c) :
    analyticFrameBound s c a b ≤ analyticFrameBound t c a b := by
  have hd := fourierNorm_mono hst (weightedFourierSummable_tangentSquareRemainder ht ha hb c)
  have hI : (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ≤
      (c - fourierNorm t (tangentSquareRemainder c a b))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hden) (by linarith)
  have hN := max_le_max (fourierNorm_mono hst ha) (fourierNorm_mono hst hb)
  unfold analyticFrameBound
  apply mul_le_mul hN (add_le_add le_rfl hI)
  · have hgap : 0 < c - fourierNorm s (tangentSquareRemainder c a b) := by linarith
    exact add_nonneg (by norm_num) (inv_nonneg.mpr hgap.le)
  · exact (fourierNorm_nonneg t a).trans (le_max_left _ _)

theorem analyticFrameBound_translate {s : ℝ} (ξ c : ℝ) {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    analyticFrameBound s c (translateFourierCoeff ξ a) (translateFourierCoeff ξ b) =
      analyticFrameBound s c a b := by
  simp only [analyticFrameBound, fourierNorm_translate,
    fourierNorm_tangentSquareRemainder_translate ξ c hs ha hb]

theorem analyticFrameBound_uniform {s c δ N : ℝ} {a b : ℤ → ℂ}
    (hδ : 0 < δ) (hNa : fourierNorm s a ≤ N) (hNb : fourierNorm s b ≤ N)
    (hgap : δ ≤ c - fourierNorm s (tangentSquareRemainder c a b)) :
    analyticFrameBound s c a b ≤ N * (1 + δ⁻¹) := by
  have hI : (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ≤ δ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hgap
  have hN : 0 ≤ N := (fourierNorm_nonneg s a).trans hNa
  have hgap0 : 0 < c - fourierNorm s (tangentSquareRemainder c a b) := lt_of_lt_of_le hδ hgap
  unfold analyticFrameBound
  exact mul_le_mul (max_le hNa hNb) (add_le_add le_rfl hI)
    (add_nonneg (by norm_num) (inv_nonneg.mpr hgap0.le)) hN

end HYM034.Foundation.Construction
