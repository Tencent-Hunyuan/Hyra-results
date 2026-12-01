module

public import HYM034.Foundation.Proofs.NormalizedMap
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem norm_pow_isBigO_of_le {E : Type*} [NormedAddCommGroup E] {k n : ℕ}
    (h : k ≤ n) :
    (fun x : E => ‖x‖ ^ n) =O[𝓝 0] (fun x => ‖x‖ ^ k) := by
  rcases h.eq_or_lt with he | hl
  · subst n
    exact isBigO_refl _ _
  · exact (isLittleO_norm_pow_norm_pow hl).isBigO

/-- Growth of order `n` forces every lower homogeneous Taylor term to vanish. -/
theorem powerSeries_lower_terms_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : FormalMultilinearSeries ℝ E F} {n : ℕ}
    (hp : HasFPowerSeriesAt f p 0)
    (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    ∀ k < n, ∀ x : E, p k (fun _ => x) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn
    have hsum : p.partialSum (k + 1) = fun x => p k (fun _ => x) := by
      funext x
      apply Finset.sum_eq_single k
      · intro j hj hjk
        exact ih j (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjk)
          (lt_trans (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjk) hkn) x
      · intro hk
        exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hr := hp.isBigO_sub_partialSum_pow (k + 1)
    simp only [zero_add, hsum] at hr
    have hg := (hf.trans (norm_pow_isBigO_of_le hkn)).sub hr
    have hdiag : (fun x => p k (fun _ => x)) =O[𝓝 (0 : E)]
        (fun x => ‖x‖ ^ (k + 1)) := by
      convert hg using 1
      funext x
      abel
    exact hdiag.continuousMultilinearMap_apply_eq_zero

/-- The first potentially nonzero Taylor term is a genuine continuous
multilinear homogeneous polynomial, with the next-order remainder estimate. -/
theorem analytic_leading_homogeneous
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {n : ℕ}
    (ha : AnalyticAt ℝ f 0)
    (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    ∃ p : E [×n]→L[ℝ] F,
      (fun x => f x - p (fun _ => x)) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)) := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨p n, ?_⟩
  have hz := powerSeries_lower_terms_zero hp hf
  have hs : p.partialSum (n + 1) = fun x => p n (fun _ => x) := by
    funext x
    apply Finset.sum_eq_single n
    · intro j hj hjn
      exact hz j (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjn) x
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  simpa only [zero_add, hs] using hp.isBigO_sub_partialSum_pow (n + 1)

end HYM034.Foundation.Construction
