module

public import HYM034.Foundation.Proofs.NewtonErrorSummation

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

def newtonError (A ε : ℝ) : ℕ → ℝ :=
  Nat.rec ε (fun n e => A * (16 : ℝ) ^ n * e ^ 2)

theorem newtonError_zero (A ε : ℝ) : newtonError A ε 0 = ε := rfl

theorem newtonError_step (A ε : ℝ) (n : ℕ) :
    newtonError A ε (n + 1) = A * (16 : ℝ) ^ n * (newtonError A ε n) ^ 2 := rfl

theorem newtonError_nonneg {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ newtonError A ε n := by
  induction n with
  | zero => exact hε
  | succ n ih => rw [newtonError_step]; positivity

def newtonBudget (B A ε : ℝ) (n : ℕ) : ℝ :=
  B * ∑ i ∈ Finset.range n, (16 : ℝ) ^ i * newtonError A ε i

theorem newtonBudget_zero (B A ε : ℝ) : newtonBudget B A ε 0 = 0 := by
  simp [newtonBudget]

theorem newtonBudget_step (B A ε : ℝ) (n : ℕ) :
    newtonBudget B A ε (n + 1) =
      newtonBudget B A ε n + B * (16 : ℝ) ^ n * newtonError A ε n := by
  simp [newtonBudget, Finset.sum_range_succ, mul_add, mul_assoc]

theorem newtonError_weighted_summable {A ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (hsmall : A * 16 * ε ≤ 1 / 2) :
    Summable (fun n => (16 : ℝ) ^ n * newtonError A ε n) ∧
      (∑' n, (16 : ℝ) ^ n * newtonError A ε n) ≤ 2 * ε := by
  exact newton_weighted_error_total_le hA (by norm_num) (by norm_num) le_rfl
    (newtonError_nonneg hA.le hε) hsmall (fun n => le_rfl)

theorem newtonError_weighted_le {A ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (hsmall : A * 16 * ε ≤ 1 / 2) (n : ℕ) :
    (16 : ℝ) ^ n * newtonError A ε n ≤ ε :=
  newton_weighted_error_le_initial hA (by norm_num) (by norm_num) le_rfl
    (newtonError_nonneg hA.le hε) (by change A * 16 * ε ≤ 1; linarith) (fun n => le_rfl) n

theorem newtonBudget_le {B A ε : ℝ} (hB : 0 ≤ B)
    (hA : 0 < A) (hε : 0 ≤ ε) (hsmall : A * 16 * ε ≤ 1 / 2) (n : ℕ) :
    newtonBudget B A ε n ≤ 2 * B * ε := by
  obtain ⟨hs, hbound⟩ := newtonError_weighted_summable hA hε hsmall
  have hpartial := hs.sum_le_tsum (Finset.range n)
    (fun i _ => mul_nonneg (by positivity) (newtonError_nonneg hA.le hε i))
  calc
    _ ≤ B * (∑' i, (16 : ℝ) ^ i * newtonError A ε i) :=
      mul_le_mul_of_nonneg_left hpartial hB
    _ ≤ B * (2 * ε) := mul_le_mul_of_nonneg_left hbound hB
    _ = _ := by ring

theorem newtonError_tendsto_zero {A ε : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (hsmall : A * 16 * ε ≤ 1 / 2) :
    Tendsto (newtonError A ε) atTop (𝓝 0) := by
  have h := newton_weighted_error_total_le hA (by norm_num : (0 : ℝ) < 16)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 16)
    (newtonError_nonneg hA.le hε) hsmall (fun n => le_rfl)
  have hs : Summable (newtonError A ε) := by simpa only [one_pow, one_mul] using h.1
  exact hs.tendsto_atTop_zero

end HYM034.Foundation.Construction
