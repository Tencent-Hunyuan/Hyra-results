import Formal.AffineResources

namespace HYM072
open Polynomial

theorem gap_bound_exact (P : ℕ→ℕ→ℝ) (k n : ℕ) :
    iteratedGapBound P k n=2^k * ∏ j∈Finset.range (k+1), (1+P j n) := by
  sorry


theorem all_stage_gaps (x : ℕ→EnergyWindow) (f : ℕ→AffineEstimate) (N : ℕ→ℕ) (P : ℕ→ℕ→ℝ)
    (mono : ∀ j, Monotone (P j)) (pos : ∀ i n, 0<P i n) (lengths : ∀ i, N i≤N (i+1))
    (start : 1/P 0 (N 0)≤(x 0).upper-(x 0).lower)
    (fits : ∀ i, (f i).Fits (x i) (x (i+1)))
    (budget : ∀ i, (f i).error≤(f i).scale*((x i).upper-(x i).lower)/8)
    (scale : ∀ i, 1/P (i+1) (N (i+1))≤(f i).scale) (k : ℕ) :
    0<(x k).upper-(x k).lower ∧ 1/iteratedGapBound P k (N k)≤(x k).upper-(x k).lower := by
  sorry


theorem gap_majorant_eval (P : ℕ→Polynomial ℕ) (k n : ℕ) :
    (↑((gapMajorant P k).eval n):ℝ)=iteratedGapBound (fun i m => ↑((P i).eval m)) k n := by
  sorry


theorem sequential_time_bound (D P : ℕ→Polynomial ℕ) (N steps inverseGap : ℕ→ℕ)
    (inv : ∀ i, inverseGap i≤(gapMajorant P i).eval (N i))
    (time : ∀ i, steps i≤(D i).eval (N i+inverseGap i))
    (out : ∀ i, N (i+1)≤steps i) (k : ℕ) :
    N k≤(sequentialTime D P k).eval (N 0) ∧
    N 0+(∑ j∈Finset.range k, steps j)≤(sequentialTime D P k).eval (N 0) := by
  sorry

end HYM072
