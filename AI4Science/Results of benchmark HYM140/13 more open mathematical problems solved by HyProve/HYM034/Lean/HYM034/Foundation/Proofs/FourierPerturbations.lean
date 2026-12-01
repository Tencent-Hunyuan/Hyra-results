module

public import HYM034.Foundation.Proofs.FourierFrameDenominator

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem fourierNorm_sub {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    fourierNorm s (fun k => a k - b k) ≤ fourierNorm s a + fourierNorm s b := by
  have h := fourierNorm_add ha (weightedFourierSummable_const_mul hb (-1))
  rw [fourierNorm_const_mul] at h
  simpa only [norm_neg, norm_one, one_mul, neg_one_mul, sub_eq_add_neg] using h

/-- Multiplication is locally Lipschitz in the actual weighted Fourier norm. -/
theorem fourierConvolution_difference_bound {s : ℝ} {a b c d : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hc : WeightedFourierSummable s c) (hd : WeightedFourierSummable s d) :
    fourierNorm s (fun k => fourierConvolution a b k - fourierConvolution c d k) ≤
      fourierNorm s (fun k => a k - c k) * fourierNorm s b +
        fourierNorm s c * fourierNorm s (fun k => b k - d k) := by
  have hac := weightedFourierSummable_sub ha hc
  have hbd := weightedFourierSummable_sub hb hd
  have hp := weightedFourierSummable_convolution hs hac hb
  have hq := weightedFourierSummable_convolution hs hc hbd
  have he : (fun k => fourierConvolution a b k - fourierConvolution c d k) =
      (fun k => fourierConvolution (fun j => a j - c j) b k +
        fourierConvolution c (fun j => b j - d j) k) := by
    apply complexFourierSeries_injective hs
      (weightedFourierSummable_sub (weightedFourierSummable_convolution hs ha hb)
        (weightedFourierSummable_convolution hs hc hd)) (weightedFourierSummable_add hp hq)
    intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    rw [complexFourierSeries_sub (weightedFourierSummable_convolution hs ha hb)
      (weightedFourierSummable_convolution hs hc hd) hx,
      complexFourierSeries_add hp hq hx,
      complexFourierSeries_convolution ha hb hx, complexFourierSeries_convolution hc hd hx,
      complexFourierSeries_convolution hac hb hx, complexFourierSeries_convolution hc hbd hx,
      complexFourierSeries_sub ha hc hx, complexFourierSeries_sub hb hd hx]
    ring
  rw [he]
  exact (fourierNorm_add hp hq).trans (add_le_add
    (fourierNorm_convolution hs hac hb) (fourierNorm_convolution hs hc hbd))

theorem fourierConvolution_square_update {s : ℝ} {a p : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hp : WeightedFourierSummable s p) :
    fourierNorm s (fun k => fourierConvolution (fun j => a j + p j) (fun j => a j + p j) k -
      fourierConvolution a a k) ≤
      2 * fourierNorm s a * fourierNorm s p + (fourierNorm s p) ^ 2 := by
  have h := fourierConvolution_difference_bound hs (weightedFourierSummable_add ha hp)
    (weightedFourierSummable_add ha hp) ha ha
  simp only [add_sub_cancel_left] at h
  have ha0 := fourierNorm_nonneg s a
  have hp0 := fourierNorm_nonneg s p
  calc
    _ ≤ fourierNorm s p * fourierNorm s (fun j => a j + p j) +
        fourierNorm s a * fourierNorm s p := h
    _ ≤ fourierNorm s p * (fourierNorm s a + fourierNorm s p) +
        fourierNorm s a * fourierNorm s p := by
      gcongr
      exact fourierNorm_add ha hp
    _ = _ := by ring

/-- The normal-frame denominator remains invertible under a quantitatively
small change of tangent. No pointwise nonvanishing assumption replaces the
analytic-norm bound. -/
theorem tangentSquareRemainder_update_bound {s c : ℝ} {a b p q : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hp : WeightedFourierSummable s p) (hq : WeightedFourierSummable s q) :
    fourierNorm s (tangentSquareRemainder c (fun k => a k + p k) (fun k => b k + q k)) ≤
      fourierNorm s (tangentSquareRemainder c a b) +
        (2 * fourierNorm s a * fourierNorm s p + (fourierNorm s p) ^ 2) +
        (2 * fourierNorm s b * fourierNorm s q + (fourierNorm s q) ^ 2) := by
  have hap := weightedFourierSummable_add ha hp
  have hbq := weightedFourierSummable_add hb hq
  have hrem := weightedFourierSummable_tangentSquareRemainder hs ha hb c
  have hdiffa := weightedFourierSummable_sub (weightedFourierSummable_convolution hs hap hap)
    (weightedFourierSummable_convolution hs ha ha)
  have hdiffb := weightedFourierSummable_sub (weightedFourierSummable_convolution hs hbq hbq)
    (weightedFourierSummable_convolution hs hb hb)
  have he : tangentSquareRemainder c (fun k => a k + p k) (fun k => b k + q k) =
      (fun k => (tangentSquareRemainder c a b k +
        (fourierConvolution (fun j => a j + p j) (fun j => a j + p j) k -
          fourierConvolution a a k)) +
        (fourierConvolution (fun j => b j + q j) (fun j => b j + q j) k -
          fourierConvolution b b k)) := by
    funext k
    simp only [tangentSquareRemainder, tangentSquareCoeff]
    ring
  rw [he]
  exact (fourierNorm_add (weightedFourierSummable_add hrem hdiffa) hdiffb).trans
    (add_le_add ((fourierNorm_add hrem hdiffa).trans
      (add_le_add le_rfl (fourierConvolution_square_update hs ha hp)))
      (fourierConvolution_square_update hs hb hq))

theorem mean_twist_perturbation {s τ ε : ℝ} {S R : ℤ → ℂ}
    (hS : WeightedFourierSummable s S) (hR : WeightedFourierSummable s R)
    (hmean : τ ≤ ‖S 0‖) (hdiff : fourierNorm s (fun k => R k - S k) ≤ ε) :
    τ - ε ≤ ‖R 0‖ := by
  have he := (fourierNorm_coeff_zero (weightedFourierSummable_sub hR hS)).trans hdiff
  have ht : ‖S 0‖ ≤ ‖R 0‖ + ‖R 0 - S 0‖ := by
    calc
      _ = ‖R 0 - (R 0 - S 0)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  linarith

end HYM034.Foundation.Construction
