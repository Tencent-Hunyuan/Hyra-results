module

public import HYM034.Foundation.Proofs.FourierFrameDenominator

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem realFourierSeries_add {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) (x : ℝ) :
    realFourierSeries (fun k => a k + b k) x = realFourierSeries a x + realFourierSeries b x := by
  have h := congrArg Complex.re (complexFourierSeries_add ha hb
    (z := (x : ℂ)) (by simpa using hs))
  simpa only [complexFourierSeries_real, realFourierSeries, Complex.add_re] using h

theorem realFourierSeries_sub {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) (x : ℝ) :
    realFourierSeries (fun k => a k - b k) x = realFourierSeries a x - realFourierSeries b x := by
  have h := congrArg Complex.re (complexFourierSeries_sub ha hb
    (z := (x : ℂ)) (by simpa using hs))
  simpa only [complexFourierSeries_real, realFourierSeries, Complex.sub_re] using h

theorem realFourierSeries_convolution {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b) (x : ℝ) :
    realFourierSeries (fourierConvolution a b) x = realFourierSeries a x * realFourierSeries b x := by
  have h := complexFourierSeries_convolution ha hb (z := (x : ℂ)) (by simpa using hs)
  rw [complexFourierSeries_real_value har, complexFourierSeries_real_value hbr] at h
  simpa only [complexFourierSeries_real, realFourierSeries, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using congrArg Complex.re h

theorem realFourierSeries_constant (c : ℂ) (x : ℝ) :
    realFourierSeries (constantFourierCoeff c) x = c.re := by
  simpa only [complexFourierSeries_real, realFourierSeries] using
    congrArg Complex.re (complexFourierSeries_constant c (x : ℂ))

theorem realFourierCoefficients_sub {a b : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (hb : RealFourierCoefficients b) :
    RealFourierCoefficients (fun k => a k - b k) := by
  intro k
  simp only [ha k, hb k, star_sub]

theorem planeFourierSeries_add {s : ℝ} {a b p q : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hp : WeightedFourierSummable s p) (hq : WeightedFourierSummable s q) (x : ℝ) :
    planeFourierSeries (fun k => a k + p k) (fun k => b k + q k) x =
      planeFourierSeries a b x + planeFourierSeries p q x := by
  ext
  · exact realFourierSeries_add hs ha hp x
  · exact realFourierSeries_add hs hb hq x

end HYM034.Foundation.Construction
