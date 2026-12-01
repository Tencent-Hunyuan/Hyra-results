module

public import HYM034.Foundation.Proofs.AnalyticLeading
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- An analytic function with a zero of order at least `n` admits a power
series whose complete multilinear coefficients vanish below order `n`.
This does not assume that arbitrary power-series coefficients are symmetric. -/
theorem analytic_series_with_zero_lower_terms
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {n : ℕ}
    (ha : AnalyticAt ℝ f 0)
    (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    ∃ p : FormalMultilinearSeries ℝ E F,
      HasFPowerSeriesAt f p 0 ∧ ∀ k < n, p k = 0 := by
  obtain ⟨p, hp⟩ := ha
  have hz := powerSeries_lower_terms_zero hp hf
  let q : FormalMultilinearSeries ℝ E F := fun k => if k < n then 0 else p k
  have hrad : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro k
    by_cases hk : k < n
    · simp [q, hk]
    · simp [q, hk]
  obtain ⟨r, hr⟩ := hp
  refine ⟨q, ⟨r, ⟨hr.r_le.trans hrad, hr.r_pos, ?_⟩⟩, ?_⟩
  · intro x hx
    apply (hr.hasSum hx).congr_fun
    intro k
    by_cases hk : k < n
    · simp [q, hk, hz k hk x]
    · simp [q, hk]
  · intro k hk
    simp [q, hk]

/-- Differentiating an analytic remainder lowers its order by one, as an
estimate in the operator norm of its actual Fréchet derivative. -/
theorem analytic_fderiv_order
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {n : ℕ}
    (ha : AnalyticAt ℝ f 0)
    (hf : f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1))) :
    fderiv ℝ f =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n) := by
  obtain ⟨p, ⟨r, hp⟩, hz⟩ := analytic_series_with_zero_lower_terms ha hf
  have hd : HasFPowerSeriesAt (fderiv ℝ f) p.derivSeries 0 :=
    hp.fderiv.hasFPowerSeriesAt
  have hs : p.derivSeries.partialSum n = 0 := by
    funext x
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k + 1 < n + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
    rw [p.derivSeries_eq_zero (hz (k + 1) hk')]
    rfl
  simpa only [zero_add, hs, Pi.zero_apply, sub_zero] using
    hd.isBigO_sub_partialSum_pow n

end HYM034.Foundation.Construction
