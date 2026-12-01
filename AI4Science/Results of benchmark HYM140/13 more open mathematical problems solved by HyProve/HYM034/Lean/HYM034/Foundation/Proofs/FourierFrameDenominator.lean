module

public import HYM034.Foundation.Proofs.FourierInverse
public import HYM034.Foundation.Proofs.PlaneFourier
public import HYM034.Foundation.Proofs.FrameBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem complexFourierSeries_real_value {a : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (x : ℝ) :
    complexFourierSeries a x = (realFourierSeries a x : ℂ) := by
  rw [complexFourierSeries_real]
  exact (Complex.conj_eq_iff_re.mp (fourierSeries_real ha x)).symm

def tangentSquareCoeff (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierConvolution a a k + fourierConvolution b b k

def tangentSquareRemainder (c : ℝ) (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  tangentSquareCoeff a b k - constantFourierCoeff c k

def tangentSquareInverse (c : ℝ) (a b : ℤ → ℂ) : ℤ → ℂ :=
  fourierReciprocalNear c (tangentSquareRemainder c a b)

theorem weightedFourierSummable_tangentSquare {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    WeightedFourierSummable s (tangentSquareCoeff a b) :=
  weightedFourierSummable_add (weightedFourierSummable_convolution hs ha ha)
    (weightedFourierSummable_convolution hs hb hb)

theorem weightedFourierSummable_tangentSquareRemainder {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) (c : ℝ) :
    WeightedFourierSummable s (tangentSquareRemainder c a b) :=
  weightedFourierSummable_sub (weightedFourierSummable_tangentSquare hs ha hb)
    (weightedFourierSummable_constant s c)

theorem complexFourierSeries_tangentSquare {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b) (x : ℝ) :
    complexFourierSeries (tangentSquareCoeff a b) x =
      (tangentSquare (planeFourierSeries a b x) : ℂ) := by
  have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
  unfold tangentSquareCoeff
  rw [complexFourierSeries_add (weightedFourierSummable_convolution hs ha ha)
    (weightedFourierSummable_convolution hs hb hb) hx,
    complexFourierSeries_convolution ha ha hx, complexFourierSeries_convolution hb hb hx,
    complexFourierSeries_real_value har, complexFourierSeries_real_value hbr]
  simp [tangentSquare, planeFourierSeries, pow_two]

/-- Control of the weighted Fourier denominator implies that the actual
tangent never vanishes, and constructs its reciprocal on the full strip. -/
theorem tangentSquareInverse_properties {s c : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hsmall : fourierNorm s (tangentSquareRemainder c a b) < c) :
    WeightedFourierSummable s (tangentSquareInverse c a b) ∧
      fourierNorm s (tangentSquareInverse c a b) ≤
        (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹ ∧
      RealFourierCoefficients (tangentSquareInverse c a b) ∧
      (∀ x : ℝ, complexFourierSeries (tangentSquareInverse c a b) x =
        ((tangentSquare (planeFourierSeries a b x))⁻¹ : ℝ)) ∧
      (∀ x : ℝ, planeFourierSeries a b x ≠ 0) := by
  have hr := weightedFourierSummable_tangentSquareRemainder hs ha hb c
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hn : fourierNorm s (tangentSquareRemainder c a b) < ‖(c : ℂ)‖ := by
    simpa [abs_of_pos hc] using hsmall
  obtain ⟨hi, hbound, he⟩ := fourierReciprocalNear_properties hs hc' hr hn
  have hv : ∀ x : ℝ, (c : ℂ) + complexFourierSeries (tangentSquareRemainder c a b) x =
      (tangentSquare (planeFourierSeries a b x) : ℂ) := by
    intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    unfold tangentSquareRemainder
    rw [complexFourierSeries_sub (weightedFourierSummable_tangentSquare hs ha hb)
      (weightedFourierSummable_constant s c) hx,
      complexFourierSeries_constant, complexFourierSeries_tangentSquare hs ha hb har hbr]
    ring
  have hiReal : ∀ x : ℝ, complexFourierSeries (tangentSquareInverse c a b) x =
      (((tangentSquare (planeFourierSeries a b x))⁻¹ : ℝ) : ℂ) := by
    intro x
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    change complexFourierSeries (fourierReciprocalNear c (tangentSquareRemainder c a b)) x = _
    rw [he x hx, hv x]
    simp
  refine ⟨hi, by simpa [tangentSquareInverse, abs_of_pos hc] using hbound, ?_, hiReal, ?_⟩
  · apply (realFourierCoefficients_iff hs (a := tangentSquareInverse c a b) hi).mpr
    intro x
    rw [← complexFourierSeries_real, hiReal]
    simp
  · intro x hzero
    have hx : |2 * Real.pi * (x : ℂ).im| ≤ s := by simpa using hs
    have hne := constant_add_series_ne_zero hr hn hx
    rw [hv x, hzero] at hne
    simp [tangentSquare] at hne

end HYM034.Foundation.Construction
