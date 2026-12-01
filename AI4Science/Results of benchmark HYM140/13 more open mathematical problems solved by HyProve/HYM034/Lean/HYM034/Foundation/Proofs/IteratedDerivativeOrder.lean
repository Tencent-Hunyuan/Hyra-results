module

public import HYM034.Foundation.Proofs.AnalyticDerivativeOrder

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem analyticAt_iteratedFDeriv_zero {f : E → F} (ha : AnalyticAt ℝ f 0) (k : ℕ) :
    AnalyticAt ℝ (iteratedFDeriv ℝ k f) 0 := by
  have hs : AnalyticOnNhd ℝ f ({0} : Set E) := by
    intro x hx
    have hx' : x = 0 := Set.mem_singleton_iff.mp hx
    simpa only [hx'] using ha
  exact hs.iteratedFDeriv k 0 (Set.mem_singleton 0)

/-- An analytic remainder of order `n+k` has its genuine `k`th Fréchet
derivative of order `n`, in the multilinear operator norm. -/
theorem analytic_iteratedFDeriv_order {f : E → F} (ha : AnalyticAt ℝ f 0)
    (k n : ℕ) (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + k))) :
    iteratedFDeriv ℝ k f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n) := by
  induction k generalizing n with
  | zero =>
    apply IsBigO.of_norm_left
    simpa only [norm_iteratedFDeriv_zero, Nat.add_zero] using hf.norm_left
  | succ k ih =>
    have hk : iteratedFDeriv ℝ k f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)) := by
      apply ih
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm k 1] using hf
    have hd := analytic_fderiv_order (analyticAt_iteratedFDeriv_zero ha k) hk
    apply IsBigO.of_norm_left
    simpa only [norm_fderiv_iteratedFDeriv, Nat.succ_eq_add_one] using hd.norm_left

/-- The order estimate includes every derivative up to any specified order;
there is no smoothness assumption left separate from analyticity. -/
theorem analytic_remainder_all_derivatives {f : E → F} {N : ℕ}
    (ha : AnalyticAt ℝ f 0) (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ N))
    (k : ℕ) (hk : k ≤ N) :
    iteratedFDeriv ℝ k f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (N - k)) := by
  apply analytic_iteratedFDeriv_order ha k (N - k)
  simpa only [Nat.sub_add_cancel hk] using hf

end HYM034.Foundation.Construction
