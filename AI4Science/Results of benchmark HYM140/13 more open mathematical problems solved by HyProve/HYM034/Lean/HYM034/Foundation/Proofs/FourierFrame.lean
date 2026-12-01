module

public import HYM034.Foundation.Proofs.FourierFrameDenominator

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def normalFirstCoeff (c : ℝ) (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  -1 * fourierConvolution b (tangentSquareInverse c a b) k

def normalSecondCoeff (c : ℝ) (a b : ℤ → ℂ) : ℤ → ℂ :=
  fourierConvolution a (tangentSquareInverse c a b)

/-- The analytic moving-frame normal has explicit weighted Fourier
coefficients, representing the actual real normal companion. -/
theorem normalCoeff_properties {s c : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hsmall : fourierNorm s (tangentSquareRemainder c a b) < c) :
    WeightedFourierSummable s (normalFirstCoeff c a b) ∧
      WeightedFourierSummable s (normalSecondCoeff c a b) ∧
      RealFourierCoefficients (normalFirstCoeff c a b) ∧
      RealFourierCoefficients (normalSecondCoeff c a b) ∧
      fourierNorm s (normalFirstCoeff c a b) ≤
        fourierNorm s b * (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ∧
      fourierNorm s (normalSecondCoeff c a b) ≤
        fourierNorm s a * (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ∧
      (∀ x : ℝ, planeFourierSeries (normalFirstCoeff c a b) (normalSecondCoeff c a b) x =
        normalCompanion (planeFourierSeries a b x)) := by
  obtain ⟨hi, hni, hir, hiv, _⟩ := tangentSquareInverse_properties hs hc ha hb har hbr hsmall
  have h₁ := weightedFourierSummable_const_mul (weightedFourierSummable_convolution hs hb hi) (-1)
  have h₂ := weightedFourierSummable_convolution hs ha hi
  have hr₁ : RealFourierCoefficients (normalFirstCoeff c a b) := by
    intro k
    change -1 * fourierConvolution b (tangentSquareInverse c a b) (-k) =
      star (-1 * fourierConvolution b (tangentSquareInverse c a b) k)
    rw [(realFourierCoefficients_convolution hs hb hi hbr hir) k, star_mul]
    simp
  have hr₂ := realFourierCoefficients_convolution hs ha hi har hir
  refine ⟨h₁, h₂, hr₁, hr₂, ?_, ?_, ?_⟩
  · change fourierNorm s (fun k => -1 * fourierConvolution b (tangentSquareInverse c a b) k) ≤ _
    rw [fourierNorm_const_mul]
    norm_num only [norm_neg, norm_one, one_mul]
    exact (fourierNorm_convolution hs hb hi).trans
      (mul_le_mul_of_nonneg_left hni (fourierNorm_nonneg s b))
  · exact (fourierNorm_convolution hs ha hi).trans
      (mul_le_mul_of_nonneg_left hni (fourierNorm_nonneg s a))
  · intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    have hn₁ : complexFourierSeries (normalFirstCoeff c a b) x =
        ((normalCompanion (planeFourierSeries a b x)).1 : ℂ) := by
      unfold normalFirstCoeff
      rw [complexFourierSeries_const_mul, complexFourierSeries_convolution hb hi hx,
        complexFourierSeries_real_value hbr, hiv x]
      simp [normalCompanion, planeFourierSeries, div_eq_mul_inv]
    have hn₂ : complexFourierSeries (normalSecondCoeff c a b) x =
        ((normalCompanion (planeFourierSeries a b x)).2 : ℂ) := by
      unfold normalSecondCoeff
      rw [complexFourierSeries_convolution ha hi hx, complexFourierSeries_real_value har, hiv x]
      simp [normalCompanion, planeFourierSeries, div_eq_mul_inv]
    apply Prod.ext
    · simpa only [planeFourierSeries, realFourierSeries, complexFourierSeries_real,
        Complex.ofReal_re] using congrArg Complex.re hn₁
    · simpa only [planeFourierSeries, realFourierSeries, complexFourierSeries_real,
        Complex.ofReal_re] using congrArg Complex.re hn₂

def frameFirstCoeff (c : ℝ) (a b u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierConvolution u a k + fourierConvolution v (normalFirstCoeff c a b) k

def frameSecondCoeff (c : ℝ) (a b u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierConvolution u b k + fourierConvolution v (normalSecondCoeff c a b) k

/-- Applying the moving frame preserves the weighted analytic space, with
an explicit norm bound for both components of the physical correction. -/
theorem frameCoeff_properties {s c : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hsmall : fourierNorm s (tangentSquareRemainder c a b) < c) :
    WeightedFourierSummable s (frameFirstCoeff c a b u v) ∧
      WeightedFourierSummable s (frameSecondCoeff c a b u v) ∧
      RealFourierCoefficients (frameFirstCoeff c a b u v) ∧
      RealFourierCoefficients (frameSecondCoeff c a b u v) ∧
      fourierNorm s (frameFirstCoeff c a b u v) ≤
        fourierNorm s u * fourierNorm s a + fourierNorm s v *
          (fourierNorm s b * (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹) ∧
      fourierNorm s (frameSecondCoeff c a b u v) ≤
        fourierNorm s u * fourierNorm s b + fourierNorm s v *
          (fourierNorm s a * (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹) ∧
      (∀ x : ℝ, planeFourierSeries (frameFirstCoeff c a b u v) (frameSecondCoeff c a b u v) x =
        tangentFrame (planeFourierSeries a b x) (planeFourierSeries u v x)) := by
  obtain ⟨hn₁, hn₂, hnr₁, hnr₂, hbound₁, hbound₂, he⟩ :=
    normalCoeff_properties hs hc ha hb har hbr hsmall
  have hua := weightedFourierSummable_convolution hs hu ha
  have hub := weightedFourierSummable_convolution hs hu hb
  have hvn₁ := weightedFourierSummable_convolution hs hv hn₁
  have hvn₂ := weightedFourierSummable_convolution hs hv hn₂
  refine ⟨weightedFourierSummable_add hua hvn₁, weightedFourierSummable_add hub hvn₂,
    realFourierCoefficients_add (realFourierCoefficients_convolution hs hu ha hur har)
      (realFourierCoefficients_convolution hs hv hn₁ hvr hnr₁),
    realFourierCoefficients_add (realFourierCoefficients_convolution hs hu hb hur hbr)
      (realFourierCoefficients_convolution hs hv hn₂ hvr hnr₂), ?_, ?_, ?_⟩
  · exact (fourierNorm_add hua hvn₁).trans (add_le_add
      (fourierNorm_convolution hs hu ha) ((fourierNorm_convolution hs hv hn₁).trans
        (mul_le_mul_of_nonneg_left hbound₁ (fourierNorm_nonneg s v))))
  · exact (fourierNorm_add hub hvn₂).trans (add_le_add
      (fourierNorm_convolution hs hu hb) ((fourierNorm_convolution hs hv hn₂).trans
        (mul_le_mul_of_nonneg_left hbound₂ (fourierNorm_nonneg s v))))
  · intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    have he₁ := congrArg Prod.fst (he x)
    have he₂ := congrArg Prod.snd (he x)
    change realFourierSeries (normalFirstCoeff c a b) x =
      (normalCompanion (planeFourierSeries a b x)).1 at he₁
    change realFourierSeries (normalSecondCoeff c a b) x =
      (normalCompanion (planeFourierSeries a b x)).2 at he₂
    apply Prod.ext
    · have h := complexFourierSeries_add hua hvn₁ hx
      rw [complexFourierSeries_convolution hu ha hx,
        complexFourierSeries_convolution hv hn₁ hx,
        complexFourierSeries_real_value hur, complexFourierSeries_real_value har,
        complexFourierSeries_real_value hvr, complexFourierSeries_real_value hnr₁] at h
      have hr := congrArg Complex.re h
      have hr' : realFourierSeries (frameFirstCoeff c a b u v) x =
          realFourierSeries u x * realFourierSeries a x +
          realFourierSeries v x * realFourierSeries (normalFirstCoeff c a b) x := by
        simpa [frameFirstCoeff, complexFourierSeries_real, realFourierSeries] using! hr
      rw [he₁] at hr'
      simpa [planeFourierSeries, tangentFrame_apply] using! hr'
    · have h := complexFourierSeries_add hub hvn₂ hx
      rw [complexFourierSeries_convolution hu hb hx,
        complexFourierSeries_convolution hv hn₂ hx,
        complexFourierSeries_real_value hur, complexFourierSeries_real_value hbr,
        complexFourierSeries_real_value hvr, complexFourierSeries_real_value hnr₂] at h
      have hr := congrArg Complex.re h
      have hr' : realFourierSeries (frameSecondCoeff c a b u v) x =
          realFourierSeries u x * realFourierSeries b x +
          realFourierSeries v x * realFourierSeries (normalSecondCoeff c a b) x := by
        simpa [frameSecondCoeff, complexFourierSeries_real, realFourierSeries] using! hr
      rw [he₂] at hr'
      simpa [planeFourierSeries, tangentFrame_apply] using! hr'

end HYM034.Foundation.Construction
