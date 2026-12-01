module

public import HYM034.Foundation.Proofs.AnalyticLeading
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem analytic_quadratic_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F}
    (ha : AnalyticAt ℝ f 0) (hd : HasFDerivAt f L 0) :
    (fun z => f z - f 0 - L z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2) := by
  obtain ⟨p, hp⟩ := ha
  have h₁ (z : E) : p 1 (fun _ => z) = L z := by
    exact congrArg (fun A : E →L[ℝ] F => A z) (hp.hasFDerivAt.unique hd)
  have hs (z : E) : p.partialSum 2 z = f 0 + L z := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hp.coeff_zero, h₁]
  simpa only [zero_add, hs, sub_add_eq_sub_sub] using hp.isBigO_sub_partialSum_pow 2

theorem cos_quadratic_remainder :
    (fun t : ℝ => Real.cos t - 1) =O[𝓝 0] (fun t => ‖t‖ ^ 2) := by
  have hd := (Real.hasDerivAt_cos 0).hasFDerivAt
  simpa using analytic_quadratic_remainder Real.analyticAt_cos hd

theorem sin_quadratic_remainder :
    (fun t : ℝ => Real.sin t - t) =O[𝓝 0] (fun t => ‖t‖ ^ 2) := by
  have hd := (Real.hasDerivAt_sin 0).hasFDerivAt
  simpa using analytic_quadratic_remainder Real.analyticAt_sin hd

end HYM034.Foundation.Construction
