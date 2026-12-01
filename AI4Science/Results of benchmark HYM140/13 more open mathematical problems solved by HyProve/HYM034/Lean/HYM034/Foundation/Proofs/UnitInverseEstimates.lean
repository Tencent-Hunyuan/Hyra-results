module

public import HYM034.Foundation.Proofs.ReciprocalTaylor
public import HYM034.Foundation.Proofs.RealFourierInverse

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem unitInverse_norm_bound {s : ℝ} {r : ℤ → ℂ}
    (hs : 0 ≤ s) (hr : WeightedFourierSummable s r) (hsmall : fourierNorm s r ≤ 1 / 2) :
    fourierNorm s (fourierReciprocalNear 1 r) ≤ 2 := by
  have hlt : fourierNorm s r < ‖(1 : ℂ)‖ := by norm_num; linarith
  have h := (fourierReciprocalNear_properties hs (by norm_num : (1 : ℂ) ≠ 0) hr hlt).2.1
  apply h.trans
  norm_num only [norm_one]
  rw [← one_div]
  apply (div_le_iff₀ (by linarith : 0 < 1 - fourierNorm s r)).mpr
  linarith

theorem unitInverse_difference_bound {s : ℝ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hr : WeightedFourierSummable s r) (hq : WeightedFourierSummable s q)
    (hrsmall : fourierNorm s r ≤ 1 / 2) (hqsmall : fourierNorm s q ≤ 1 / 2) :
    fourierNorm s (fun k => fourierReciprocalNear 1 r k - fourierReciprocalNear 1 q k) ≤
      4 * fourierNorm s (fun k => q k - r k) := by
  have hrl : fourierNorm s r < ‖(1 : ℂ)‖ := by norm_num; linarith
  have hql : fourierNorm s q < ‖(1 : ℂ)‖ := by norm_num; linarith
  have h := fourierReciprocalNear_difference_bound hs (by norm_num : (1 : ℂ) ≠ 0) hr hq hrl hql
  norm_num only [norm_one] at h
  have ir : (1 - fourierNorm s r)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - fourierNorm s r)).mpr
    linarith
  have iq : (1 - fourierNorm s q)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - fourierNorm s q)).mpr
    linarith
  have nr := fourierNorm_nonneg s r
  have nq := fourierNorm_nonneg s q
  have nd := fourierNorm_nonneg s (fun k => q k - r k)
  have ir0 : 0 ≤ (1 - fourierNorm s r)⁻¹ := inv_nonneg.mpr (by linarith)
  have iq0 : 0 ≤ (1 - fourierNorm s q)⁻¹ := inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (1 - fourierNorm s r)⁻¹ * fourierNorm s (fun k => q k - r k) *
        (1 - fourierNorm s q)⁻¹ := h
    _ ≤ 2 * fourierNorm s (fun k => q k - r k) * 2 := by gcongr
    _ = _ := by ring

theorem unitInverse_taylor_bound {s : ℝ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hr : WeightedFourierSummable s r) (hq : WeightedFourierSummable s q)
    (hrsmall : fourierNorm s r ≤ 1 / 2) (hqsmall : fourierNorm s q ≤ 1 / 2) :
    WeightedFourierSummable s (reciprocalTaylorRemainder 1 r q) ∧
      fourierNorm s (reciprocalTaylorRemainder 1 r q) ≤
        8 * (fourierNorm s (fun k => q k - r k)) ^ 2 := by
  have hrl : fourierNorm s r < ‖(1 : ℂ)‖ := by norm_num; linarith
  have hql : fourierNorm s q < ‖(1 : ℂ)‖ := by norm_num; linarith
  obtain ⟨hw, h⟩ := reciprocalTaylorRemainder_bound hs (by norm_num : (1 : ℂ) ≠ 0) hr hq hrl hql
  norm_num only [norm_one] at h
  have ir : (1 - fourierNorm s r)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - fourierNorm s r)).mpr
    linarith
  have iq : (1 - fourierNorm s q)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - fourierNorm s q)).mpr
    linarith
  have nr := fourierNorm_nonneg s r
  have nq := fourierNorm_nonneg s q
  have nd := fourierNorm_nonneg s (fun k => q k - r k)
  have ir0 : 0 ≤ (1 - fourierNorm s r)⁻¹ := inv_nonneg.mpr (by linarith)
  have iq0 : 0 ≤ (1 - fourierNorm s q)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨hw, h.trans ?_⟩
  calc
    _ ≤ 2 ^ 2 * (fourierNorm s (fun k => q k - r k)) ^ 2 * 2 := by gcongr
    _ = _ := by ring

theorem real_unitInverse_taylor {s : ℝ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hr : WeightedFourierSummable s r) (hq : WeightedFourierSummable s q)
    (hrr : RealFourierCoefficients r) (hqr : RealFourierCoefficients q)
    (hrsmall : fourierNorm s r < 1) (hqsmall : fourierNorm s q < 1) :
    RealFourierCoefficients (reciprocalTaylorRemainder 1 r q) ∧
      ∀ x, realFourierSeries (reciprocalTaylorRemainder 1 r q) x =
        (1 + realFourierSeries q x)⁻¹ - (1 + realFourierSeries r x)⁻¹ +
          ((1 + realFourierSeries r x)⁻¹) ^ 2 *
            (realFourierSeries q x - realFourierSeries r x) := by
  have pr := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hr hrr hrsmall
  have pq := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hq hqr hqsmall
  simp only [Complex.ofReal_one] at pr pq
  obtain ⟨hir, hirr, _, hrval, _⟩ := pr
  obtain ⟨hiq, hiqr, _, hqval, _⟩ := pq
  have hh := weightedFourierSummable_sub hq hr
  have hhr := realFourierCoefficients_sub hqr hrr
  have hrr := weightedFourierSummable_convolution hs hir hir
  have hrrr := realFourierCoefficients_convolution hs hir hir hirr hirr
  refine ⟨realFourierCoefficients_add (realFourierCoefficients_sub hiqr hirr)
    (realFourierCoefficients_convolution hs hrr hh hrrr hhr), ?_⟩
  intro x
  unfold reciprocalTaylorRemainder
  rw [realFourierSeries_add hs (weightedFourierSummable_sub hiq hir)
      (weightedFourierSummable_convolution hs hrr hh),
    realFourierSeries_sub hs hiq hir, realFourierSeries_convolution hs hrr hh hrrr hhr,
    realFourierSeries_convolution hs hir hir hirr hirr, realFourierSeries_sub hs hq hr,
    hrval x, hqval x]
  ring

end HYM034.Foundation.Construction
