module

public import HYM034.Foundation.Proofs.Multiplier

@[expose] public section

noncomputable section

namespace HYM034.Foundation.Construction

/-- A polynomial lower bound on approximation by every rational number.
The denominator is positive; reduction to lowest terms is not assumed. -/
def DiophantineLowerBound (ξ C : ℝ) (K : ℕ) : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → C ≤ |ξ - (p : ℝ) / q| * (q : ℝ) ^ K

/-- The elementary rational-shift argument in the submitted proof, with an
explicit uniform constant and without discarding any positive shifts.
Obtaining the initial bound for the particular multiplier is a separate task. -/
theorem uniform_rational_shift {ξ C : ℝ} {K : ℕ}
    (hC : 0 < C) (hξ : DiophantineLowerBound ξ C K) :
    ∃ Γ > 0, ∀ k : ℕ, 0 < k →
      DiophantineLowerBound (ξ + 1 / k) Γ (K * K + K) := by
  let Γ := min (C / 2) (C * (C / 2) ^ K)
  have hhalf : 0 < C / 2 := half_pos hC
  refine ⟨Γ, lt_min hhalf (mul_pos hC (pow_pos hhalf _)), ?_⟩
  intro k hk p q hq
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) ^ K := pow_pos hq' K
  let A : ℝ := |ξ + 1 / k - (p : ℝ) / q|
  have hA : 0 ≤ A := abs_nonneg _
  by_cases hsmall : 2 * (q : ℝ) ^ K ≤ C * k
  · have htriangle : |ξ - (p : ℝ) / q| ≤ A + 1 / k := by
      calc
        _ = |(ξ + 1 / k - (p : ℝ) / q) + -(1 / k)| := by congr 1; ring
        _ ≤ A + |-(1 / (k : ℝ))| := abs_add_le _ _
        _ = A + 1 / k := by rw [abs_neg, abs_of_pos (one_div_pos.mpr hk')]
    have hb := hξ p q hq
    have ht := mul_le_mul_of_nonneg_right htriangle hqp.le
    have hdiv : (q : ℝ) ^ K / k ≤ C / 2 := by
      apply (div_le_iff₀ hk').mpr
      nlinarith
    have hhalfA : C / 2 ≤ A * (q : ℝ) ^ K := by
      rw [add_mul, one_div_mul_eq_div] at ht
      linarith
    have hexp : K ≤ K * K + K := Nat.le_add_left _ _
    calc
      Γ ≤ C / 2 := min_le_left _ _
      _ ≤ A * (q : ℝ) ^ K := hhalfA
      _ ≤ A * (q : ℝ) ^ (K * K + K) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hexp) hA
  · have hlarge : (C / 2) * k ≤ (q : ℝ) ^ K := by linarith
    have hp := pow_le_pow_left₀ (mul_nonneg hhalf.le hk'.le) hlarge K
    have hprod : (C / 2) ^ K * (k : ℝ) ^ K ≤ (q : ℝ) ^ (K * K) := by
      simpa [mul_pow, pow_mul] using hp
    have hrewrite :
        ξ - (((k : ℤ) * p - q : ℤ) : ℝ) / ((k * q : ℕ) : ℝ) =
        ξ + 1 / k - (p : ℝ) / q := by
      push_cast
      field_simp
      ring
    have hb := hξ ((k : ℤ) * p - q) (k * q) (Nat.mul_pos hk hq)
    rw [hrewrite, Nat.cast_mul, mul_pow] at hb
    have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hhalf.le K)
    have hp' := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg hA hqp.le)
    calc
      Γ ≤ C * (C / 2) ^ K := min_le_right _ _
      _ ≤ (A * ((k : ℝ) ^ K * (q : ℝ) ^ K)) * (C / 2) ^ K := hb'
      _ ≤ (A * (q : ℝ) ^ K) * (q : ℝ) ^ (K * K) := by nlinarith [hp']
      _ = A * (q : ℝ) ^ (K * K + K) := by rw [pow_add]; ring

end HYM034.Foundation.Construction
