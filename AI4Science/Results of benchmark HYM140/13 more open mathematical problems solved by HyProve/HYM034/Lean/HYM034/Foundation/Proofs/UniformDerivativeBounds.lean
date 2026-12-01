module

public import HYM034.Foundation.Proofs.IteratedDerivativeOrder

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem order_bound_on_ball {f : E → F} {n : ℕ}
    (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    ∃ C > 0, ∃ δ > 0, ∀ x : E, ‖x‖ < δ → ‖f x‖ ≤ C * ‖x‖ ^ n := by
  obtain ⟨C, hC, hc⟩ := hf.exists_pos
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hc.bound
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro x hx
  simpa using hb (by simpa only [dist_zero_right] using hx)

/-- A single positive constant and a single neighborhood control all requested
derivatives. The estimates use the operator norm, not selected directions. -/
theorem analytic_uniform_derivative_bounds [CompleteSpace F] {f : E → F} {N : ℕ}
    (ha : AnalyticAt ℝ f 0) (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ N))
    (r : ℕ) (hr : r ≤ N) :
    ∃ C > 0, ∃ δ > 0, ∀ k ≤ r, ∀ x : E, ‖x‖ < δ →
      ‖iteratedFDeriv ℝ k f x‖ ≤ C * ‖x‖ ^ (N - k) := by
  induction r with
  | zero =>
    obtain ⟨C, hC, δ, hδ, hb⟩ := order_bound_on_ball
      (analytic_remainder_all_derivatives ha hf 0 (Nat.zero_le N))
    refine ⟨C, hC, δ, hδ, ?_⟩
    intro k hk x hx
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact hb x hx
  | succ r ih =>
    obtain ⟨C, hC, δ, hδ, hb⟩ := ih (by omega)
    obtain ⟨D, hD, ε, hε, hd⟩ := order_bound_on_ball
      (analytic_remainder_all_derivatives ha hf (r + 1) hr)
    refine ⟨max C D, lt_max_of_lt_left hC, min δ ε, lt_min hδ hε, ?_⟩
    intro k hk x hx
    by_cases hkr : k ≤ r
    · exact (hb k hkr x (lt_of_lt_of_le hx (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left C D) (pow_nonneg (norm_nonneg x) _))
    · have he : k = r + 1 := by omega
      subst k
      exact (hd x (lt_of_lt_of_le hx (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right C D) (pow_nonneg (norm_nonneg x) _))

end HYM034.Foundation.Construction
