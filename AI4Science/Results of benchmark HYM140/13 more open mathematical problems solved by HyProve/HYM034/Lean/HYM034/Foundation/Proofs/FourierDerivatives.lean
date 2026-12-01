module

public import HYM034.Foundation.Proofs.ComplexFourier

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def fourierMultiplier (k : ℤ) : ℂ := Complex.I * (2 * Real.pi * (k : ℝ) : ℝ)

def fourierDerivativeCoeff (n : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  fourierMultiplier k ^ n * a k

def fourierDerivativeBound (n : ℕ) (δ : ℝ) : ℝ :=
  (2 * Real.pi) ^ n * (n.factorial : ℝ) / δ ^ n

theorem norm_fourierMultiplier (k : ℤ) :
    ‖fourierMultiplier k‖ = 2 * Real.pi * k.natAbs := by
  simp [fourierMultiplier, abs_of_pos Real.pi_pos]

theorem hasDerivAt_fourierCharacter (k : ℤ) (z : ℂ) :
    HasDerivAt (fourierCharacter k) (fourierMultiplier k * fourierCharacter k z) z := by
  change HasDerivAt (fun w : ℂ => Complex.exp (fourierMultiplier k * w))
    (fourierMultiplier k * Complex.exp (fourierMultiplier k * z)) z
  convert! (Complex.hasDerivAt_exp (fourierMultiplier k * z)).comp z
    ((hasDerivAt_id z).const_mul (fourierMultiplier k)) using 1
  simp [mul_comm]

theorem fourierWeight_derivative_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (s : ℝ) (a : ℤ → ℂ) (k : ℤ) :
    fourierWeight s (fourierDerivativeCoeff n a) k ≤
      fourierDerivativeBound n δ * fourierWeight (s + δ) a k := by
  have he := polynomial_exponential_loss n hδ (Nat.cast_nonneg k.natAbs) s
  unfold fourierWeight fourierDerivativeCoeff fourierDerivativeBound
  rw [norm_mul, norm_pow, norm_fourierMultiplier, mul_pow]
  calc
    _ = (2 * Real.pi) ^ n * ‖a k‖ *
        ((k.natAbs : ℝ) ^ n * Real.exp (s * k.natAbs)) := by ring
    _ ≤ (2 * Real.pi) ^ n * ‖a k‖ *
        ((n.factorial : ℝ) / δ ^ n * Real.exp ((s + δ) * k.natAbs)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem weightedFourierSummable_derivative (n : ℕ) {s δ : ℝ} {a : ℤ → ℂ}
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    WeightedFourierSummable s (fourierDerivativeCoeff n a) := by
  apply (ha.mul_left (fourierDerivativeBound n δ)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · exact fourierWeight_derivative_bound n hδ s a

theorem fourierDerivativeSum_bound (n : ℕ) {s δ : ℝ} {a : ℤ → ℂ}
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    (∑' k, fourierWeight s (fourierDerivativeCoeff n a) k) ≤
      fourierDerivativeBound n δ * ∑' k, fourierWeight (s + δ) a k := by
  calc
    _ ≤ ∑' k, fourierDerivativeBound n δ * fourierWeight (s + δ) a k :=
      (weightedFourierSummable_derivative n hδ ha).tsum_le_tsum
        (fourierWeight_derivative_bound n hδ s a)
        (ha.mul_left (fourierDerivativeBound n δ))
    _ = _ := tsum_mul_left

theorem complexFourierSeries_deriv {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) {z : ℂ} (hz : z ∈ fourierStrip s) :
    deriv (complexFourierSeries a) z =
      complexFourierSeries (fourierDerivativeCoeff 1 a) z := by
  have he : ∀ k : ℤ, DifferentiableOn ℂ (fun w => a k * fourierCharacter k w)
      (fourierStrip s) := by
    intro k
    unfold fourierCharacter
    fun_prop
  have hsum := Complex.hasSum_deriv_of_summable_norm ha he (isOpen_fourierStrip s)
    (fun k w hw => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_fourierCharacter_le k hw.le) (norm_nonneg _)) hz
  have hd : ∀ k : ℤ, deriv (fun w => a k * fourierCharacter k w) z =
      fourierDerivativeCoeff 1 a k * fourierCharacter k z := by
    intro k
    rw [((hasDerivAt_fourierCharacter k z).const_mul (a k)).deriv]
    simp only [fourierDerivativeCoeff, pow_one]
    ring
  simpa only [complexFourierSeries, hd] using! hsum.tsum_eq.symm

end HYM034.Foundation.Construction
