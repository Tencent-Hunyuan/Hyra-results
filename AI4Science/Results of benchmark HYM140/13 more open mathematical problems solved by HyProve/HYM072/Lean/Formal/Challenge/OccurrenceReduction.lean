import Formal.OccurrenceReduction

namespace HYM072
open Encoding
variable {n m M : ℕ}

theorem precision_for_occurrences (N : ℕ) (g : ℚ) (hN : 1≤N) (hg : 0<g) :
    let K := chainCount reductionScaleConstant N g
    let L := chainScale K
    20≤K ∧ (N:ℚ)≤L ∧ 1536*80000*(N:ℚ)^10*(1/g)≤L := by
  sorry


theorem tolerance_for_occurrences (m M : ℕ) (L g : ℚ) (hL : 0<L) (hg : 0<g) :
    0<portTolerance m M L g ∧ (m+2*(M:ℚ))*portTolerance m M L g≤g/(2048*L^3) := by
  sorry


theorem scaled_assembly_error (N : ℕ) (g : ℚ) (hN : 1≤N) (hg : 0<g) (hm : m≤N) (hM : M≤N)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let K := chainCount reductionScaleConstant N g
    let L := chainScale K
    let ε := portTolerance m M L g
    let G := assembleOccurrences K ε w u v
    |matrixGround (graphOp fixedInteraction G.network.graph)-((assemblyOffset K ε w u v:ℝ)+
        (chainAlpha L:ℝ)*matrixGround (workTerms w+pairTerms u v))|≤((chainAlpha L*g/16:ℚ):ℝ) := by
  sorry

end HYM072
