module

public import HYM034.Foundation.Proofs.DiscreteSmallDivisors

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def rotationCohomologyCoeff (ξ : ℝ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then 0 else a k / (unitRotation (k * ξ) - 1)

def fourierWeight (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : ℝ :=
  ‖a k‖ * Real.exp (s * k.natAbs)

def WeightedFourierSummable (s : ℝ) (a : ℤ → ℂ) : Prop :=
  Summable (fourierWeight s a)

theorem rotationCohomologyCoeff_bound {ξ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (a : ℤ → ℂ) (k : ℤ) :
    ‖rotationCohomologyCoeff ξ a k‖ ≤ ‖a k‖ * ((k.natAbs : ℝ) ^ (K - 1) / (4 * C)) := by
  by_cases hk : k = 0
  · simp only [rotationCohomologyCoeff, ite_eq_left hk, norm_zero]
    positivity
  · simp only [rotationCohomologyCoeff, ite_eq_right hk, div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_left (discrete_small_divisor_inverse_bound hC hB hK k hk)
      (norm_nonneg _)

/-- Exponential loss absorbs every fixed polynomial coefficient loss. -/
theorem polynomial_exponential_loss (m : ℕ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (s : ℝ) :
    x ^ m * Real.exp (s * x) ≤ (m.factorial : ℝ) / δ ^ m * Real.exp ((s + δ) * x) := by
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hp : 0 < δ ^ m := pow_pos hδ m
  have ht := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (δ * x) (mul_nonneg hδ.le hx) m)
  rw [mul_pow] at ht
  have hxpow : x ^ m ≤ (m.factorial : ℝ) / δ ^ m * Real.exp (δ * x) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    nlinarith
  calc
    x ^ m * Real.exp (s * x) ≤
        ((m.factorial : ℝ) / δ ^ m * Real.exp (δ * x)) * Real.exp (s * x) :=
      mul_le_mul_of_nonneg_right hxpow (Real.exp_pos _).le
    _ = (m.factorial : ℝ) / δ ^ m * Real.exp ((s + δ) * x) := by
      rw [add_mul, Real.exp_add]
      ring

def cohomologyBound (C δ : ℝ) (K : ℕ) : ℝ :=
  ((K - 1).factorial : ℝ) / (4 * C * δ ^ (K - 1))

theorem fourierWeight_cohomology_bound {ξ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) (a : ℤ → ℂ) (k : ℤ) :
    fourierWeight s (rotationCohomologyCoeff ξ a) k ≤
      cohomologyBound C δ K * fourierWeight (s + δ) a k := by
  have hc := rotationCohomologyCoeff_bound hC hB hK a k
  have hx : (0 : ℝ) ≤ k.natAbs := Nat.cast_nonneg _
  have he := polynomial_exponential_loss (K - 1) hδ hx s
  unfold fourierWeight cohomologyBound
  calc
    _ ≤ (‖a k‖ * ((k.natAbs : ℝ) ^ (K - 1) / (4 * C))) *
        Real.exp (s * k.natAbs) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = (‖a k‖ / (4 * C)) * ((k.natAbs : ℝ) ^ (K - 1) *
        Real.exp (s * k.natAbs)) := by ring
    _ ≤ (‖a k‖ / (4 * C)) * (((K - 1).factorial : ℝ) / δ ^ (K - 1) *
        Real.exp ((s + δ) * k.natAbs)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- The Fourier coefficients of the discrete cohomological solution remain
absolutely summable with every strictly smaller exponential weight. -/
theorem weightedFourierSummable_cohomology {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    WeightedFourierSummable s (rotationCohomologyCoeff ξ a) := by
  apply (ha.mul_left (cohomologyBound C δ K)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  · exact fourierWeight_cohomology_bound hC hB hK hδ s a

theorem weightedFourierSum_cohomology_bound {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    (∑' k, fourierWeight s (rotationCohomologyCoeff ξ a) k) ≤
      cohomologyBound C δ K * ∑' k, fourierWeight (s + δ) a k := by
  have hb := weightedFourierSummable_cohomology hC hB hK hδ ha
  calc
    _ ≤ ∑' k, cohomologyBound C δ K * fourierWeight (s + δ) a k :=
      hb.tsum_le_tsum (fourierWeight_cohomology_bound hC hB hK hδ s a)
        (ha.mul_left (cohomologyBound C δ K))
    _ = _ := tsum_mul_left

end HYM034.Foundation.Construction
