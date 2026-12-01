module

public import HYM034.Foundation.Proofs.CircleFourier

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def twoModeCoeff (a b : ℂ) (k : ℤ) : ℂ :=
  singleFourierCoeff 1 a k + singleFourierCoeff (-1) b k

theorem weightedFourierSummable_twoMode (s : ℝ) (a b : ℂ) :
    WeightedFourierSummable s (twoModeCoeff a b) :=
  weightedFourierSummable_add (weightedFourierSummable_single _ _ _) (weightedFourierSummable_single _ _ _)

theorem twoModeCoeff_convolution (a b c d : ℂ) :
    fourierConvolution (twoModeCoeff a b) (twoModeCoeff c d) =
      fun k => singleFourierCoeff 2 (a*c) k +
        singleFourierCoeff 0 (a*d+b*c) k + singleFourierCoeff (-2) (b*d) k := by
  funext k
  unfold fourierConvolution
  rw [tsum_eq_sum (s := ({1,-1} : Finset ℤ)) (fun j hj => by
    have hj' : j ≠ 1 ∧ j ≠ -1 := by simpa using hj
    simp [twoModeCoeff, singleFourierCoeff, hj'.1, hj'.2])]
  by_cases h₂ : k = 2
  · simp [twoModeCoeff, singleFourierCoeff, h₂]
  by_cases h₀ : k = 0
  · simp [twoModeCoeff, singleFourierCoeff, h₀]
  by_cases hn₂ : k = -2
  · simp [twoModeCoeff, singleFourierCoeff, hn₂]
  have h₁ : k - 1 ≠ 1 := by omega
  have h₂' : k - 1 ≠ -1 := by omega
  have h₃ : k + 1 ≠ 1 := by omega
  have h₄ : k + 1 ≠ -1 := by omega
  simp [twoModeCoeff, singleFourierCoeff, h₂, h₀, hn₂, h₁, h₂', h₃, h₄]

theorem twoModeCoeff_square_sum_remainder (a b u v : ℂ) (c : ℝ)
    (hc : 2*(a*b+u*v) = (c : ℂ)) :
    tangentSquareRemainder c (twoModeCoeff a b) (twoModeCoeff u v) =
      fun k => singleFourierCoeff 2 (a^2+u^2) k + singleFourierCoeff (-2) (b^2+v^2) k := by
  unfold tangentSquareRemainder tangentSquareCoeff
  rw [twoModeCoeff_convolution, twoModeCoeff_convolution]
  funext k
  by_cases h₂ : k = 2
  · simp [singleFourierCoeff, constantFourierCoeff, h₂, pow_two]
  by_cases h₀ : k = 0
  · simp [singleFourierCoeff, constantFourierCoeff, h₀]
    linear_combination hc
  by_cases hn₂ : k = -2
  · simp [singleFourierCoeff, constantFourierCoeff, hn₂, pow_two]
  simp [singleFourierCoeff, constantFourierCoeff, h₂, h₀, hn₂]

theorem twoModeCoeff_square_sum_norm (s : ℝ) (a b u v : ℂ) (c : ℝ)
    (hc : 2*(a*b+u*v) = (c : ℂ)) :
    fourierNorm s (tangentSquareRemainder c (twoModeCoeff a b) (twoModeCoeff u v)) ≤
      (‖a^2+u^2‖+‖b^2+v^2‖)*Real.exp (2*s) := by
  rw [twoModeCoeff_square_sum_remainder a b u v c hc]
  have h := fourierNorm_add (weightedFourierSummable_single s 2 (a^2+u^2))
    (weightedFourierSummable_single s (-2) (b^2+v^2))
  rw [fourierNorm_single, fourierNorm_single] at h
  norm_num at h
  simpa only [mul_comm s 2, add_mul] using h

end HYM034.Foundation.Construction
