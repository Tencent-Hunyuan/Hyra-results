import Formal.OccurrenceSize

namespace HYM072
open Polynomial
variable {n m M : ℕ}

theorem occurrence_size_arguments (N : ℕ) (R : Polynomial ℕ) (g : ℚ) (hg : 0<g)
    (inv : 1/g≤(↑(R.eval N) : ℚ)) (hm : m≤N) (hM : M≤N) :
    let K := chainCount reductionScaleConstant N g
    let ε := portTolerance m M (chainScale K) g
    K≤(chainCountPoly R).eval N ∧ 1/ε≤(↑((inverseTolerancePoly R).eval N):ℚ) ∧
      portSizeArgument K ε≤(gridArgumentPoly R).eval N ∧ assemblyUses K m M≤(portCallsPoly R).eval N := by
  sorry

end HYM072
