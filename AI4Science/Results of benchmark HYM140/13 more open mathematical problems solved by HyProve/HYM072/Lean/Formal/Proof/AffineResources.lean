import Formal.AffineResources
import Formal.Proof.Affine
import Formal.Proof.AssemblySize
import Mathlib.Tactic
namespace HYM072
open Polynomial

theorem gap_bound_exact (P : ℕ→ℕ→ℝ) (k n : ℕ) :
    iteratedGapBound P k n=2^k * ∏ j∈Finset.range (k+1), (1+P j n) := by
  induction k with
  | zero => simp [iteratedGapBound]
  | succ k ih => rw [iteratedGapBound,ih,Finset.prod_range_succ (n:=k+1),pow_succ]; ring

theorem all_stage_gaps (x : ℕ→EnergyWindow) (f : ℕ→AffineEstimate) (N : ℕ→ℕ) (P : ℕ→ℕ→ℝ)
    (mono : ∀ j, Monotone (P j)) (pos : ∀ i n, 0<P i n) (lengths : ∀ i, N i≤N (i+1))
    (start : 1/P 0 (N 0)≤(x 0).upper-(x 0).lower)
    (fits : ∀ i, (f i).Fits (x i) (x (i+1)))
    (budget : ∀ i, (f i).error≤(f i).scale*((x i).upper-(x i).lower)/8)
    (scale : ∀ i, 1/P (i+1) (N (i+1))≤(f i).scale) (k : ℕ) :
    0<(x k).upper-(x k).lower ∧ 1/iteratedGapBound P k (N k)≤(x k).upper-(x k).lower := by
  have positive (i n : ℕ) : 0 < iteratedGapBound P i n := by
    induction i with
    | zero => simp only [iteratedGapBound]; linarith [pos 0 n]
    | succ i ih => rw [iteratedGapBound]; exact mul_pos (by positivity) (by linarith [pos (i+1) n])
  have inc (i : ℕ) : Monotone (iteratedGapBound P i) := by
    intro a b h
    induction i with
    | zero => simp only [iteratedGapBound]; linarith [mono 0 h]
    | succ i ih =>
      simp only [iteratedGapBound]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ih (by norm_num)) (add_le_add_right (mono _ h) 1)
        (by linarith [pos (i+1) a]) (mul_nonneg (by norm_num) (positive _ _).le)
  suffices H : 1/iteratedGapBound P k (N k)≤(x k).upper-(x k).lower from ⟨(one_div_pos.mpr (positive _ _)).trans_le H,H⟩
  induction k with
  | zero => exact (one_div_le_one_div_of_le (pos _ _) (by simp [iteratedGapBound])).trans start
  | succ k ih =>
    let G := iteratedGapBound P k (N (k+1))
    let p := P (k+1) (N (k+1))
    have gp : 0<G := positive _ _
    have pp : 0<p := pos _ _
    have prior := (one_div_le_one_div_of_le (positive k (N k)) (inc k (lengths k))).trans ih
    have mult := mul_le_mul (scale k) prior (one_div_pos.mpr gp).le (fits k).1.le
    apply le_trans _ (affine_gap _ _ _ (fits k) (budget k))
    calc
      1/(2*G*(1+p)) ≤ 3/4*(1/p*(1/G)) := by field_simp; nlinarith [mul_pos gp pp]
      _ ≤ _ := by nlinarith only [mult]

theorem gap_majorant_eval (P : ℕ→Polynomial ℕ) (k n : ℕ) :
    (↑((gapMajorant P k).eval n):ℝ)=iteratedGapBound (fun i m => ↑((P i).eval m)) k n := by
  induction k with
  | zero => simp [gapMajorant,iteratedGapBound]
  | succ k ih => simp [gapMajorant,iteratedGapBound,ih]

theorem sequential_time_bound (D P : ℕ→Polynomial ℕ) (N steps inverseGap : ℕ→ℕ)
    (inv : ∀ i, inverseGap i≤(gapMajorant P i).eval (N i))
    (time : ∀ i, steps i≤(D i).eval (N i+inverseGap i))
    (out : ∀ i, N (i+1)≤steps i) (k : ℕ) :
    N k≤(sequentialTime D P k).eval (N 0) ∧
    N 0+(∑ j∈Finset.range k, steps j)≤(sequentialTime D P k).eval (N 0) := by
  induction k with
  | zero => simp [sequentialTime]
  | succ k ih =>
    have bound := (time k).trans (nat_poly_mono (D k)
      (Nat.add_le_add ih.1 ((inv k).trans (nat_poly_mono (gapMajorant P k) ih.1))))
    simp only [sequentialTime,eval_add,eval_comp,Finset.sum_range_succ]
    dsimp only at bound
    obtain ⟨_,ht⟩ := ih
    have hs := out k
    omega
end HYM072
