module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The scalar error recurrence used with geometrically shrinking analytic
strips. This does not assume existence of a Newton correction. -/
theorem quadratic_error_decay {A B q : ℝ} {e : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (he : ∀ n, 0 ≤ e n)
    (h₀ : A * B * e 0 ≤ q)
    (hstep : ∀ n, e (n + 1) ≤ A * B ^ n * (e n) ^ 2) :
    ∀ n, A * B ^ (n + 1) * e n ≤ q ^ (2 ^ n) := by
  intro n
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
      calc
        A * B ^ (n + 1 + 1) * e (n + 1) ≤
            A * B ^ (n + 1 + 1) * (A * B ^ n * (e n) ^ 2) :=
          mul_le_mul_of_nonneg_left (hstep n) (by positivity)
        _ = (A * B ^ (n + 1) * e n) ^ 2 := by simp only [pow_succ]; ring
        _ ≤ (q ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hA.le (pow_nonneg hB.le _)) (he n)) ih 2
        _ = q ^ (2 ^ (n + 1)) := by rw [pow_succ (2 : ℕ), pow_mul]

/-- Geometric derivative losses remain summable when dominated by the strip
loss factor in the quadratic recurrence. -/
theorem weighted_quadratic_error_bound {A B D q : ℝ} {e : ℕ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D) (hDB : D ≤ B)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (he : ∀ n, 0 ≤ e n)
    (h₀ : A * B * e 0 ≤ q)
    (hstep : ∀ n, e (n + 1) ≤ A * B ^ n * (e n) ^ 2) (n : ℕ) :
    D ^ n * e n ≤ (q / (A * B)) * q ^ n := by
  have hn : n + 1 ≤ 2 ^ n := by
    have h : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hx : A * B * (D ^ n * e n) ≤ q ^ (n + 1) := by
    calc
      _ ≤ A * B * (B ^ n * e n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD hDB n) (he n)) (by positivity)
      _ = A * B ^ (n + 1) * e n := by rw [pow_succ]; ring
      _ ≤ q ^ (2 ^ n) := quadratic_error_decay hA hB he h₀ hstep n
      _ ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq hq1 hn
  have hAB : 0 < A * B := mul_pos hA hB
  calc
    D ^ n * e n ≤ q ^ (n + 1) / (A * B) :=
      (le_div_iff₀ hAB).mpr (by nlinarith [hx])
    _ = _ := by rw [pow_succ]; ring

/-- A complete-space sequence converges once its actual corrections and errors
satisfy the Newton estimates. The estimates still have to be established for
the nonlinear map before this theorem can be applied. -/
theorem newton_sequence_converges {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A B D q L : ℝ} {e : ℕ → ℝ} {u : ℕ → X}
    (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D) (hDB : D ≤ B)
    (hq : 0 ≤ q) (hq1 : q < 1) (hL : 0 ≤ L) (he : ∀ n, 0 ≤ e n)
    (h₀ : A * B * e 0 ≤ q)
    (hstep : ∀ n, e (n + 1) ≤ A * B ^ n * (e n) ^ 2)
    (hcor : ∀ n, dist (u n) (u (n + 1)) ≤ L * (D ^ n * e n)) :
    ∃ ulim, Tendsto u atTop (𝓝 ulim) ∧
      ∀ n, dist (u n) ulim ≤ (L * (q / (A * B))) * q ^ n / (1 - q) := by
  have hc : ∀ n, dist (u n) (u (n + 1)) ≤ (L * (q / (A * B))) * q ^ n := by
    intro n
    calc
      _ ≤ L * (D ^ n * e n) := hcor n
      _ ≤ L * ((q / (A * B)) * q ^ n) :=
        mul_le_mul_of_nonneg_left
          (weighted_quadratic_error_bound hA hB hD hDB hq hq1.le he h₀ hstep n) hL
      _ = _ := by ring
  obtain ⟨ulim, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq1 hc)
  exact ⟨ulim, hu, fun n => dist_le_of_le_geometric_of_tendsto q _ hq1 hc hu n⟩

end HYM034.Foundation.Construction
