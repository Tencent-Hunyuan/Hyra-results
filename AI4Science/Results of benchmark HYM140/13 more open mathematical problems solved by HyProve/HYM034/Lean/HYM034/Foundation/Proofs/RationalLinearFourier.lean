module

public import HYM034.Foundation.Proofs.RationalMapFourier
public import HYM034.Foundation.Proofs.RationalDerivative

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def localInvWLinearFourier (a b h j : ℤ → ℂ) (k : ℤ) : ℂ :=
  -1 * fourierConvolution (fourierConvolution (localInvWFourier a b) (localInvWFourier a b))
    (localWFourier h j) k

def localQLinearFourier (a b h j : ℤ → ℂ) (k : ℤ) : ℂ :=
  localWFourier h j k - (1 / 2 : ℂ) * (h k - localInvWLinearFourier a b h j k)

def localInvQLinearFourier (a b h j : ℤ → ℂ) (k : ℤ) : ℂ :=
  -1 * fourierConvolution (fourierConvolution (localInvQFourier a b) (localInvQFourier a b))
    (localQLinearFourier a b h j) k

def localTLinearFourier (a b h j : ℤ → ℂ) (k : ℤ) : ℂ :=
  h k - localInvWLinearFourier a b h j k + localInvQLinearFourier a b h j k

/-- The Fourier linearization is the true derivative of the original map,
including the derivatives of both reciprocal factors. -/
theorem localTLinearFourier_properties {s : ℝ} {a b h j : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hh : WeightedFourierSummable s h) (hj : WeightedFourierSummable s j)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hhr : RealFourierCoefficients h) (hjr : RealFourierCoefficients j)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1) :
    WeightedFourierSummable s (localTLinearFourier a b h j) ∧
      WeightedFourierSummable s (localQLinearFourier a b h j) ∧
      RealFourierCoefficients (localTLinearFourier a b h j) ∧
      RealFourierCoefficients (localQLinearFourier a b h j) ∧
      (∀ x, planeFourierSeries (localTLinearFourier a b h j) (localQLinearFourier a b h j) x =
        rationalTDerivative (planeFourierSeries a b x) (planeFourierSeries h j x)) := by
  obtain ⟨hA, hAr, hQ, hQr, hAval, hQval⟩ := localQFourier_properties hs ha hb har hbr hw
  obtain ⟨hB, hBr, _, hBval, _⟩ := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hQ hQr hq
  simp only [Complex.ofReal_one] at hB hBr hBval
  change WeightedFourierSummable s (localInvQFourier a b) at hB
  change RealFourierCoefficients (localInvQFourier a b) at hBr
  change ∀ x, realFourierSeries (localInvQFourier a b) x =
    (1 + realFourierSeries (localQFourier a b) x)⁻¹ at hBval
  have hdW : WeightedFourierSummable s (localWFourier h j) := weightedFourierSummable_sub hj hh
  have hdWr : RealFourierCoefficients (localWFourier h j) := realFourierCoefficients_sub hjr hhr
  have hAA := weightedFourierSummable_convolution hs hA hA
  have hBB := weightedFourierSummable_convolution hs hB hB
  have hAAr := realFourierCoefficients_convolution hs hA hA hAr hAr
  have hBBr := realFourierCoefficients_convolution hs hB hB hBr hBr
  have hAAW := weightedFourierSummable_convolution hs hAA hdW
  have hAAWr := realFourierCoefficients_convolution hs hAA hdW hAAr hdWr
  have hdA : WeightedFourierSummable s (localInvWLinearFourier a b h j) :=
    weightedFourierSummable_const_mul hAAW (-1)
  have hdAr : RealFourierCoefficients (localInvWLinearFourier a b h j) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using!
      realFourierCoefficients_const_mul hAAWr (-1)
  have hdh := weightedFourierSummable_sub hh hdA
  have hdhr := realFourierCoefficients_sub hhr hdAr
  have hdQ : WeightedFourierSummable s (localQLinearFourier a b h j) :=
    weightedFourierSummable_sub hdW (weightedFourierSummable_const_mul hdh (1 / 2))
  have hdQr : RealFourierCoefficients (localQLinearFourier a b h j) := by
    apply realFourierCoefficients_sub hdWr
    simpa using! realFourierCoefficients_const_mul hdhr (1 / 2)
  have hBBQ := weightedFourierSummable_convolution hs hBB hdQ
  have hBBQr := realFourierCoefficients_convolution hs hBB hdQ hBBr hdQr
  have hdB : WeightedFourierSummable s (localInvQLinearFourier a b h j) :=
    weightedFourierSummable_const_mul hBBQ (-1)
  have hdBr : RealFourierCoefficients (localInvQLinearFourier a b h j) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using!
      realFourierCoefficients_const_mul hBBQr (-1)
  refine ⟨weightedFourierSummable_add hdh hdB, hdQ,
    realFourierCoefficients_add hdhr hdBr, hdQr, ?_⟩
  intro x
  have hdAval : realFourierSeries (localInvWLinearFourier a b h j) x =
      -(1 + ((planeFourierSeries a b x).2 - (planeFourierSeries a b x).1))⁻¹ ^ 2 *
        ((planeFourierSeries h j x).2 - (planeFourierSeries h j x).1) := by
    change realFourierSeries (fun k => (-1 : ℂ) * fourierConvolution
      (fourierConvolution (localInvWFourier a b) (localInvWFourier a b)) (localWFourier h j) k) x = _
    have hn : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
    rw [hn]
    rw [realFourierSeries_real_mul, realFourierSeries_convolution hs hAA hdW hAAr hdWr,
      realFourierSeries_convolution hs hA hA hAr hAr, hAval x]
    change -1 * ((_ * _) * realFourierSeries (fun k => j k - h k) x) = _
    rw [realFourierSeries_sub hs hj hh]
    simp only [planeFourierSeries]
    have he : 1 + realFourierSeries b x - realFourierSeries a x =
        1 + (realFourierSeries b x - realFourierSeries a x) := by ring
    rw [he]
    ring
  have hdQval : realFourierSeries (localQLinearFourier a b h j) x =
      rationalQDerivative (planeFourierSeries a b x) (planeFourierSeries h j x) := by
    change realFourierSeries (fun k => localWFourier h j k - (1 / 2 : ℂ) *
      (h k - localInvWLinearFourier a b h j k)) x = _
    rw [realFourierSeries_sub hs hdW (weightedFourierSummable_const_mul hdh (1 / 2))]
    have he : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [he, realFourierSeries_real_mul, realFourierSeries_sub hs hh hdA, hdAval]
    change realFourierSeries (fun k => j k - h k) x - _ = _
    rw [realFourierSeries_sub hs hj hh]
    simp [rationalQDerivative, wL, fstL, sndL, planeFourierSeries, inv_pow]
    ring
  have hdBval : realFourierSeries (localInvQLinearFourier a b h j) x =
      -(1 + Q (planeFourierSeries a b x))⁻¹ ^ 2 *
        rationalQDerivative (planeFourierSeries a b x) (planeFourierSeries h j x) := by
    change realFourierSeries (fun k => (-1 : ℂ) * fourierConvolution
      (fourierConvolution (localInvQFourier a b) (localInvQFourier a b))
        (localQLinearFourier a b h j) k) x = _
    have hn : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
    rw [hn]
    rw [realFourierSeries_real_mul, realFourierSeries_convolution hs hBB hdQ hBBr hdQr,
      realFourierSeries_convolution hs hB hB hBr hBr, hBval x, hQval x, hdQval]
    ring
  apply Prod.ext
  · change realFourierSeries (fun k => h k - localInvWLinearFourier a b h j k +
        localInvQLinearFourier a b h j k) x = _
    rw [realFourierSeries_add hs hdh hdB, realFourierSeries_sub hs hh hdA, hdAval, hdBval]
    simp [rationalTDerivative, wL, fstL, sndL, planeFourierSeries, inv_pow]
    ring
  · exact hdQval

end HYM034.Foundation.Construction
