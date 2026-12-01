module

public import HYM034.Foundation.Proofs.NewtonConvergence

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Summability of all geometrically weighted errors, with the exact initial
error retained in the bound. This controls cumulative curve/tangent changes. -/
theorem newton_weighted_error_summable {A B D : ℝ} {e : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D) (hDB : D ≤ B)
    (he : ∀ n, 0 ≤ e n) (hsmall : A * B * e 0 < 1)
    (hstep : ∀ n, e (n + 1) ≤ A * B ^ n * (e n) ^ 2) :
    Summable (fun n => D ^ n * e n) ∧
      (∑' n, D ^ n * e n) ≤ e 0 / (1 - A * B * e 0) := by
  have he₀ := he 0
  let q := A * B * e 0
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := hsmall
  have hbound (n : ℕ) : D ^ n * e n ≤ e 0 * q ^ n := by
    have h := weighted_quadratic_error_bound hA hB hD hDB hq hq1.le he (le_refl q) hstep n
    have hdiv : q / (A * B) = e 0 := by dsimp [q]; field_simp
    simpa only [hdiv] using h
  have hs : Summable (fun n : ℕ => e 0 * q ^ n) :=
    (summable_geometric_of_lt_one hq hq1).mul_left (e 0)
  have hs' : Summable (fun n => D ^ n * e n) :=
    hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hD n) (he n)) hbound
  refine ⟨hs', ?_⟩
  calc
    _ ≤ ∑' n : ℕ, e 0 * q ^ n := hs'.tsum_le_tsum hbound hs
    _ = e 0 / (1 - A * B * e 0) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
      rfl

theorem newton_weighted_error_total_le {A B D : ℝ} {e : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D) (hDB : D ≤ B)
    (he : ∀ n, 0 ≤ e n) (hsmall : A * B * e 0 ≤ 1 / 2)
    (hstep : ∀ n, e (n + 1) ≤ A * B ^ n * (e n) ^ 2) :
    Summable (fun n => D ^ n * e n) ∧ (∑' n, D ^ n * e n) ≤ 2 * e 0 := by
  obtain ⟨hs, hsum⟩ := newton_weighted_error_summable hA hB hD hDB he (by linarith) hstep
  refine ⟨hs, hsum.trans ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < 1 - A * B * e 0)).mpr
  nlinarith [he 0, mul_le_mul_of_nonneg_left hsmall (he 0)]

theorem newton_weighted_error_le_initial {A B D : ℝ} {e : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D) (hDB : D ≤ B)
    (he : ∀ n, 0 ≤ e n) (hsmall : A * B * e 0 ≤ 1)
    (hstep : ∀ n, e (n + 1) ≤ A * B ^ n * (e n) ^ 2) (n : ℕ) :
    D ^ n * e n ≤ e 0 := by
  have he₀ := he 0
  have hq : 0 ≤ A * B * e 0 := by positivity
  have h := weighted_quadratic_error_bound hA hB hD hDB hq hsmall he (le_refl _) hstep n
  have hdiv : (A * B * e 0) / (A * B) = e 0 := by field_simp
  rw [hdiv] at h
  exact h.trans (mul_le_of_le_one_right (he 0) (pow_le_one₀ hq hsmall))

end HYM034.Foundation.Construction
