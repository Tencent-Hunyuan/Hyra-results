import Formal.MainHardness

namespace HYM072
open Polynomial PolynomialMaps DenseRows Encoding

theorem fixed_target_hardness (bh : ∃ S : ℕ[X],StoqMAHard (generalIsingProblem S))
    (T : ℝ[X]) (positive : ∀ n : ℕ,0<n→0<T.eval (n:ℝ)) :
    StoqMAHard (sihProblem fixedInteraction (fun n => T.eval (n:ℝ))) := by
  sorry


theorem fixed_target_completeness (bh : ∃ S : ℕ[X],StoqMAHard (generalIsingProblem S))
    (T : ℝ[X]) (positive : ∀ n : ℕ,0<n→0<T.eval (n:ℝ)) :
    StoqMAComplete (sihProblem fixedInteraction (fun n => T.eval (n:ℝ))) := by
  sorry


theorem positive_integer_target_unit_minorant (T : ℝ[X])
    (integer : ∀ n : ℕ,0<n→∃ k : ℤ,T.eval (n:ℝ)=(k:ℝ))
    (positive : ∀ n : ℕ,0<n→0<T.eval (n:ℝ)) :
    ∀ n : ℕ,0<n→(1:ℝ)≤T.eval (n:ℝ) := by
  sorry


theorem instancewise_polynomial_gap (N : ℕ) (hn : 0<N) (g : ℚ) :
    (∃ P : ℚ[X],nonnegativeCoeffs P ∧ P≠0 ∧ 1/P.eval (N:ℚ)≤g) ↔ 0<g := by
  sorry


theorem union_gap_hardness (bh : ∃ S : ℕ[X],StoqMAHard (generalIsingProblem S)) :
    StoqMAHard (unionGapSIH fixedInteraction) := by
  sorry

end HYM072
