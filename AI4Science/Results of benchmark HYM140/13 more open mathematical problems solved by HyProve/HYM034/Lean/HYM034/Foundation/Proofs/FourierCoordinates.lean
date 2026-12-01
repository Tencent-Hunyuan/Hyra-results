module

public import HYM034.Foundation.Proofs.AnalyticFrameControl
public import HYM034.Foundation.Proofs.RealFourierOperations
public import HYM034.Foundation.Proofs.FourierPerturbations

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def coordinatesFirstCoeff (c : ℝ) (a b u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierConvolution u (normalSecondCoeff c a b) k -
    fourierConvolution v (normalFirstCoeff c a b) k

def coordinatesSecondCoeff (a b u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierConvolution a v k - fourierConvolution b u k

/-- The inverse moving frame is an operator on the actual analytic Fourier
space. Its two coordinates represent the true real inverse frame. -/
theorem coordinatesCoeff_properties {s c : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hden : fourierNorm s (tangentSquareRemainder c a b) < c) :
    WeightedFourierSummable s (coordinatesFirstCoeff c a b u v) ∧
      WeightedFourierSummable s (coordinatesSecondCoeff a b u v) ∧
      RealFourierCoefficients (coordinatesFirstCoeff c a b u v) ∧
      RealFourierCoefficients (coordinatesSecondCoeff a b u v) ∧
      (∀ x, planeFourierSeries (coordinatesFirstCoeff c a b u v)
          (coordinatesSecondCoeff a b u v) x =
        frameCoordinates (planeFourierSeries a b x) (planeFourierSeries u v x)) ∧
      max (fourierNorm s (coordinatesFirstCoeff c a b u v))
          (fourierNorm s (coordinatesSecondCoeff a b u v)) ≤
        2 * analyticFrameBound s c a b * max (fourierNorm s u) (fourierNorm s v) := by
  obtain ⟨hn₁, hn₂, hn₁r, hn₂r, hn₁b, hn₂b, hnval⟩ :=
    normalCoeff_properties hs hc ha hb har hbr hden
  have hun := weightedFourierSummable_convolution hs hu hn₂
  have hvn := weightedFourierSummable_convolution hs hv hn₁
  have hav := weightedFourierSummable_convolution hs ha hv
  have hbu := weightedFourierSummable_convolution hs hb hu
  refine ⟨weightedFourierSummable_sub hun hvn, weightedFourierSummable_sub hav hbu,
    realFourierCoefficients_sub (realFourierCoefficients_convolution hs hu hn₂ hur hn₂r)
      (realFourierCoefficients_convolution hs hv hn₁ hvr hn₁r),
    realFourierCoefficients_sub (realFourierCoefficients_convolution hs ha hv har hvr)
      (realFourierCoefficients_convolution hs hb hu hbr hur), ?_, ?_⟩
  · intro x
    have hnval₁ := congrArg Prod.fst (hnval x)
    have hnval₂ := congrArg Prod.snd (hnval x)
    change realFourierSeries (normalFirstCoeff c a b) x =
      (normalCompanion (planeFourierSeries a b x)).1 at hnval₁
    change realFourierSeries (normalSecondCoeff c a b) x =
      (normalCompanion (planeFourierSeries a b x)).2 at hnval₂
    apply Prod.ext
    · change realFourierSeries (fun k => fourierConvolution u (normalSecondCoeff c a b) k -
        fourierConvolution v (normalFirstCoeff c a b) k) x = _
      rw [realFourierSeries_sub hs hun hvn, realFourierSeries_convolution hs hu hn₂ hur hn₂r,
        realFourierSeries_convolution hs hv hn₁ hvr hn₁r, hnval₁, hnval₂]
      simp [frameCoordinates, planeFourierSeries, fstL, sndL]
      ring
    · change realFourierSeries (fun k => fourierConvolution a v k - fourierConvolution b u k) x = _
      rw [realFourierSeries_sub hs hav hbu, realFourierSeries_convolution hs ha hv har hvr,
        realFourierSeries_convolution hs hb hu hbr hur]
      simp [frameCoordinates, planeFourierSeries, fstL, sndL]
      ring
  · let N := max (fourierNorm s a) (fourierNorm s b)
    let M := max (fourierNorm s u) (fourierNorm s v)
    let D := (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹
    have hN : 0 ≤ N := (fourierNorm_nonneg s a).trans (le_max_left _ _)
    have hM : 0 ≤ M := (fourierNorm_nonneg s u).trans (le_max_left _ _)
    have hD : 0 ≤ D := inv_nonneg.mpr (sub_pos.mpr hden).le
    have haN : fourierNorm s a ≤ N := le_max_left _ _
    have hbN : fourierNorm s b ≤ N := le_max_right _ _
    have huM : fourierNorm s u ≤ M := le_max_left _ _
    have hvM : fourierNorm s v ≤ M := le_max_right _ _
    have hn₁N : fourierNorm s (normalFirstCoeff c a b) ≤ N * D :=
      hn₁b.trans (mul_le_mul_of_nonneg_right hbN hD)
    have hn₂N : fourierNorm s (normalSecondCoeff c a b) ≤ N * D :=
      hn₂b.trans (mul_le_mul_of_nonneg_right haN hD)
    change max _ _ ≤ 2 * (N * (1 + D)) * M
    apply max_le
    · calc
        _ ≤ fourierNorm s (fourierConvolution u (normalSecondCoeff c a b)) +
            fourierNorm s (fourierConvolution v (normalFirstCoeff c a b)) := fourierNorm_sub hun hvn
        _ ≤ fourierNorm s u * fourierNorm s (normalSecondCoeff c a b) +
            fourierNorm s v * fourierNorm s (normalFirstCoeff c a b) :=
          add_le_add (fourierNorm_convolution hs hu hn₂) (fourierNorm_convolution hs hv hn₁)
        _ ≤ M * (N * D) + M * (N * D) := by gcongr <;> exact fourierNorm_nonneg _ _
        _ ≤ _ := by nlinarith [mul_nonneg hN hM]
    · calc
        _ ≤ fourierNorm s (fourierConvolution a v) + fourierNorm s (fourierConvolution b u) :=
          fourierNorm_sub hav hbu
        _ ≤ fourierNorm s a * fourierNorm s v + fourierNorm s b * fourierNorm s u :=
          add_le_add (fourierNorm_convolution hs ha hv) (fourierNorm_convolution hs hb hu)
        _ ≤ N * M + N * M := by gcongr <;> exact fourierNorm_nonneg _ _
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hM) hD]

end HYM034.Foundation.Construction
