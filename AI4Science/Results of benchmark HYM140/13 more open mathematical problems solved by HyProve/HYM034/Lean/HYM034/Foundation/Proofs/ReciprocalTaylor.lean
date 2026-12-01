module

public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def reciprocalTaylorRemainder (c : ℂ) (r q : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierReciprocalNear c q k - fourierReciprocalNear c r k +
    fourierConvolution (fourierConvolution (fourierReciprocalNear c r) (fourierReciprocalNear c r))
      (fun j => q j - r j) k

/-- Exact Taylor remainder for the inverse in the analytic Fourier algebra.
The identity is coefficientwise, justified by uniqueness of convergent Fourier
series, and therefore controls the norm needed for a further Newton step. -/
theorem reciprocalTaylorRemainder_identity {s : ℝ} {c : ℂ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : c ≠ 0) (hr : WeightedFourierSummable s r)
    (hq : WeightedFourierSummable s q) (hrsmall : fourierNorm s r < ‖c‖)
    (hqsmall : fourierNorm s q < ‖c‖) :
    reciprocalTaylorRemainder c r q =
      fourierConvolution
        (fourierConvolution (fourierReciprocalNear c r) (fourierReciprocalNear c r))
        (fourierConvolution (fourierConvolution (fun j => q j - r j) (fun j => q j - r j))
          (fourierReciprocalNear c q)) := by
  obtain ⟨hir, _, her⟩ := fourierReciprocalNear_properties hs hc hr hrsmall
  obtain ⟨hiq, _, heq⟩ := fourierReciprocalNear_properties hs hc hq hqsmall
  have hh := weightedFourierSummable_sub hq hr
  have hrr := weightedFourierSummable_convolution hs hir hir
  have hhh := weightedFourierSummable_convolution hs hh hh
  have hhhq := weightedFourierSummable_convolution hs hhh hiq
  apply complexFourierSeries_injective hs
    (weightedFourierSummable_add (weightedFourierSummable_sub hiq hir)
      (weightedFourierSummable_convolution hs hrr hh))
    (weightedFourierSummable_convolution hs hrr hhhq)
  intro x
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  rw [complexFourierSeries_add (weightedFourierSummable_sub hiq hir)
      (weightedFourierSummable_convolution hs hrr hh) hx,
    complexFourierSeries_sub hiq hir hx,
    complexFourierSeries_convolution hrr hh hx,
    complexFourierSeries_convolution hrr hhhq hx,
    complexFourierSeries_convolution hhh hiq hx,
    complexFourierSeries_convolution hh hh hx,
    complexFourierSeries_convolution hir hir hx,
    complexFourierSeries_sub hq hr hx, her x hx, heq x hx]
  have hnr := constant_add_series_ne_zero hr hrsmall hx
  have hnq := constant_add_series_ne_zero hq hqsmall hx
  field_simp
  ring

theorem reciprocalTaylorRemainder_bound {s : ℝ} {c : ℂ} {r q : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : c ≠ 0) (hr : WeightedFourierSummable s r)
    (hq : WeightedFourierSummable s q) (hrsmall : fourierNorm s r < ‖c‖)
    (hqsmall : fourierNorm s q < ‖c‖) :
    WeightedFourierSummable s (reciprocalTaylorRemainder c r q) ∧
      fourierNorm s (reciprocalTaylorRemainder c r q) ≤
        ((‖c‖ - fourierNorm s r)⁻¹) ^ 2 *
          (fourierNorm s (fun j => q j - r j)) ^ 2 * (‖c‖ - fourierNorm s q)⁻¹ := by
  obtain ⟨hir, hnr, _⟩ := fourierReciprocalNear_properties hs hc hr hrsmall
  obtain ⟨hiq, hnq, _⟩ := fourierReciprocalNear_properties hs hc hq hqsmall
  have hh := weightedFourierSummable_sub hq hr
  have hrr := weightedFourierSummable_convolution hs hir hir
  have hhh := weightedFourierSummable_convolution hs hh hh
  have hhhq := weightedFourierSummable_convolution hs hhh hiq
  rw [reciprocalTaylorRemainder_identity hs hc hr hq hrsmall hqsmall]
  refine ⟨weightedFourierSummable_convolution hs hrr hhhq, ?_⟩
  have hir0 := fourierNorm_nonneg s (fourierReciprocalNear c r)
  have hiq0 := fourierNorm_nonneg s (fourierReciprocalNear c q)
  have hh0 := fourierNorm_nonneg s (fun j => q j - r j)
  have hrr0 := fourierNorm_nonneg s (fourierConvolution (fourierReciprocalNear c r) (fourierReciprocalNear c r))
  have hdr0 : 0 ≤ (‖c‖ - fourierNorm s r)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hrsmall).le
  have hdq0 : 0 ≤ (‖c‖ - fourierNorm s q)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hqsmall).le
  calc
    _ ≤ fourierNorm s (fourierConvolution (fourierReciprocalNear c r) (fourierReciprocalNear c r)) *
        fourierNorm s (fourierConvolution (fourierConvolution (fun j => q j - r j) (fun j => q j - r j))
          (fourierReciprocalNear c q)) := fourierNorm_convolution hs hrr hhhq
    _ ≤ (fourierNorm s (fourierReciprocalNear c r) * fourierNorm s (fourierReciprocalNear c r)) *
        ((fourierNorm s (fun j => q j - r j) * fourierNorm s (fun j => q j - r j)) *
          fourierNorm s (fourierReciprocalNear c q)) := by
      apply mul_le_mul
      · exact fourierNorm_convolution hs hir hir
      · exact (fourierNorm_convolution hs hhh hiq).trans
          (mul_le_mul_of_nonneg_right (fourierNorm_convolution hs hh hh) hiq0)
      · exact fourierNorm_nonneg _ _
      · positivity
    _ ≤ ((‖c‖ - fourierNorm s r)⁻¹ * (‖c‖ - fourierNorm s r)⁻¹) *
        ((fourierNorm s (fun j => q j - r j) * fourierNorm s (fun j => q j - r j)) *
          (‖c‖ - fourierNorm s q)⁻¹) := by gcongr
    _ = _ := by ring

end HYM034.Foundation.Construction
