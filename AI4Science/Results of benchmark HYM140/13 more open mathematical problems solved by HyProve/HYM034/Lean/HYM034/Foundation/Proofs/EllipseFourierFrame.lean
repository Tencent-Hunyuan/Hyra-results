module

public import HYM034.Foundation.Proofs.LinearCircleFourier
public import HYM034.Foundation.Proofs.TwoModeFourier
public import HYM034.Foundation.Proofs.ComplexJets

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def ellipseModeFirst (r : ℝ) : ℂ :=
  ((Real.pi * r / 2 : ℝ) : ℂ) * (-(gamma : ℂ)⁻¹ + Complex.I * gamma)

def ellipseModeSecond (r : ℝ) : ℂ := (2 * Real.pi * r / gamma : ℝ)

def ellipseTangentMean (r : ℝ) : ℝ := 12 * Real.pi ^ 2 * r ^ 2 / gamma ^ 2

theorem ellipse_tangent_coeff_first (r : ℝ) :
    fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r) =
      twoModeCoeff (ellipseModeFirst r) (star (ellipseModeFirst r)) := by
  funext k
  have ht (x : Plane) : thetaEquiv.symm x = thetaInv x := rfl
  by_cases h₁ : k = 1
  · simp [fourierDerivativeCoeff, linearCircleFirstCoeff, twoModeCoeff, ellipseModeFirst,
      cosFourierCoeff, sinFourierCoeff, singleFourierCoeff, h₁, ht, thetaInv, fourierMultiplier]
    ring_nf
    simp [Complex.I_sq]
    ring
  by_cases h₂ : k = -1
  · simp [fourierDerivativeCoeff, linearCircleFirstCoeff, twoModeCoeff, ellipseModeFirst,
      cosFourierCoeff, sinFourierCoeff, singleFourierCoeff, h₂, ht, thetaInv, fourierMultiplier]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp [fourierDerivativeCoeff, linearCircleFirstCoeff, twoModeCoeff,
    cosFourierCoeff, sinFourierCoeff, singleFourierCoeff, h₁, h₂]

theorem ellipse_tangent_coeff_second (r : ℝ) :
    fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r) =
      twoModeCoeff (ellipseModeSecond r) (ellipseModeSecond r) := by
  funext k
  have ht (x : Plane) : thetaEquiv.symm x = thetaInv x := rfl
  by_cases h₁ : k = 1
  · simp [fourierDerivativeCoeff, linearCircleSecondCoeff, twoModeCoeff, ellipseModeSecond,
      cosFourierCoeff, sinFourierCoeff, singleFourierCoeff, h₁, ht, thetaInv, fourierMultiplier]
    ring_nf
    simp [Complex.I_sq]
  by_cases h₂ : k = -1
  · simp [fourierDerivativeCoeff, linearCircleSecondCoeff, twoModeCoeff, ellipseModeSecond,
      cosFourierCoeff, sinFourierCoeff, singleFourierCoeff, h₂, ht, thetaInv, fourierMultiplier]
    ring_nf
    simp [Complex.I_sq]
  simp [fourierDerivativeCoeff, linearCircleSecondCoeff, twoModeCoeff,
    cosFourierCoeff, sinFourierCoeff, singleFourierCoeff, h₁, h₂]

theorem ellipse_tangent_mean_identity (r : ℝ) :
    2 * (ellipseModeFirst r * star (ellipseModeFirst r) +
      ellipseModeSecond r * ellipseModeSecond r) = (ellipseTangentMean r : ℂ) := by
  apply Complex.ext
  all_goals simp [ellipseModeFirst, ellipseModeSecond, ellipseTangentMean, Complex.mul_re,
    Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq, pow_two]
  all_goals field_simp [ne_of_gt gamma_pos]
  all_goals ring_nf
  all_goals simp only [gamma_fourth]
  all_goals ring

theorem ellipse_second_mode_identity (r : ℝ) :
    ellipseModeFirst r ^ 2 + ellipseModeSecond r ^ 2 =
      ((Real.pi ^ 2 * r ^ 2 / 2 : ℝ) : ℂ) * (5 / (gamma : ℂ) ^ 2 - Complex.I) := by
  apply Complex.ext
  all_goals simp [ellipseModeFirst, ellipseModeSecond, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq, pow_two]
  all_goals field_simp [ne_of_gt gamma_pos]
  all_goals ring_nf
  all_goals simp only [gamma_fourth]
  all_goals ring

theorem ellipse_second_mode_norm_bound (r : ℝ) :
    ‖ellipseModeFirst r ^ 2 + ellipseModeSecond r ^ 2‖ ≤
      (Real.pi ^ 2 * r ^ 2 / 2) * (5 / gamma ^ 2 + 1) := by
  rw [ellipse_second_mode_identity, norm_mul]
  have h : ‖5 / (gamma : ℂ) ^ 2 - Complex.I‖ ≤ 5 / gamma ^ 2 + 1 := by
    calc
      _ ≤ ‖5 / (gamma : ℂ) ^ 2‖ + ‖Complex.I‖ := norm_sub_le _ _
      _ = _ := by simp [norm_pow, abs_of_pos gamma_pos]
  simpa [abs_of_nonneg (show 0 ≤ Real.pi ^ 2 * r ^ 2 / 2 by positivity)] using
    mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi ^ 2 * r ^ 2 / 2 by positivity)

theorem ellipse_tangent_square_remainder_bound (s r : ℝ) :
    fourierNorm s (tangentSquareRemainder (ellipseTangentMean r)
      (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
      (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r))) ≤
        Real.pi ^ 2 * r ^ 2 * (5 / gamma ^ 2 + 1) * Real.exp (2*s) := by
  rw [ellipse_tangent_coeff_first, ellipse_tangent_coeff_second]
  have hs : star (ellipseModeSecond r) = ellipseModeSecond r := by simp [ellipseModeSecond]
  have he : star (ellipseModeFirst r) ^ 2 + ellipseModeSecond r ^ 2 =
      star (ellipseModeFirst r ^ 2 + ellipseModeSecond r ^ 2) := by simp [hs]
  have h := twoModeCoeff_square_sum_norm s (ellipseModeFirst r) (star (ellipseModeFirst r))
    (ellipseModeSecond r) (ellipseModeSecond r) (ellipseTangentMean r) (ellipse_tangent_mean_identity r)
  rw [he, norm_star] at h
  calc
    _ ≤ _ := h
    _ ≤ (2 * ((Real.pi ^ 2 * r ^ 2 / 2) * (5 / gamma ^ 2 + 1))) * Real.exp (2*s) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [ellipse_second_mode_norm_bound r]
    _ = _ := by ring

end HYM034.Foundation.Construction
