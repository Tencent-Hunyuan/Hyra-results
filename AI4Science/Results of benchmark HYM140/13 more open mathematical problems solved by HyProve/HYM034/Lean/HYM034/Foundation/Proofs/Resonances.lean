module

public import HYM034.Foundation.Proofs.QuadraticNormalization

@[expose] public section

noncomputable section

namespace HYM034.Foundation.Construction

theorem multiplier_pow_injective : Function.Injective (fun n : ℕ => multiplier ^ n) := by
  have hf (i j : ℕ) (hij : i < j) (he : multiplier ^ i = multiplier ^ j) : False := by
    have hp : multiplier ^ (j - i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i multiplier_ne_zero)
      rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one]
      exact he.symm
    exact multiplier_pow_ne_one (j - i) (Nat.sub_pos_of_lt hij) hp
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (hf i j hij he)
  · exact hij
  · exact False.elim (hf j i hji he.symm)

theorem multiplier_mixed_pow_cancel (j k : ℕ) :
    (multiplier ^ j * (star multiplier) ^ k) * multiplier ^ k = multiplier ^ j := by
  have hs : star multiplier * multiplier = 1 := by
    simpa only [mul_comm] using multiplier_mul_star
  rw [mul_assoc, ← mul_pow, hs, one_pow, mul_one]

/-- All resonances at all finite orders are identified, not merely those
appearing in the first three degrees. -/
theorem multiplier_resonance_iff (j k : ℕ) :
    multiplier ^ j * (star multiplier) ^ k = multiplier ↔ j = k + 1 := by
  constructor
  · intro h
    apply multiplier_pow_injective
    calc
      multiplier ^ j = (multiplier ^ j * (star multiplier) ^ k) * multiplier ^ k :=
        (multiplier_mixed_pow_cancel j k).symm
      _ = multiplier * multiplier ^ k := by rw [h]
      _ = multiplier ^ (k + 1) := by rw [pow_succ, mul_comm]
  · rintro rfl
    apply mul_right_cancel₀ (pow_ne_zero k multiplier_ne_zero)
    rw [multiplier_mixed_pow_cancel, pow_succ, mul_comm]

def homologicalDenominator (j k : ℕ) : ℂ :=
  multiplier ^ j * (star multiplier) ^ k - multiplier

theorem homologicalDenominator_ne_zero (j k : ℕ) (hjk : j ≠ k + 1) :
    homologicalDenominator j k ≠ 0 := by
  simpa only [homologicalDenominator, sub_ne_zero] using
    (multiplier_resonance_iff j k).not.mpr hjk

/-- Each nonresonant monomial has a unique solution of the coefficient equation. -/
theorem homological_coefficient_solution (j k : ℕ) (hjk : j ≠ k + 1) (a : ℂ) :
    ∃! h : ℂ, homologicalDenominator j k * h = a := by
  have hd := homologicalDenominator_ne_zero j k hjk
  refine ⟨a / homologicalDenominator j k, ?_, ?_⟩
  · exact mul_div_cancel₀ _ hd
  · intro h he
    apply mul_left_cancel₀ hd
    rw [he, mul_div_cancel₀ _ hd]

end HYM034.Foundation.Construction
