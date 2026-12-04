import Formal.ChainPrecisionWords

namespace HYM072.OccurrenceTiles
open BitArithmetic Encoding OffsetFormula

theorem power_formula_value (e : OffsetFormula) (x : Fin 8 → ℚ) (k : ℕ) :
    (powFormula e k).value x=(e.value x)^k := by
  sorry


theorem parameter_words (inputs : Fin 8 → RatioExpr I) (v : I → ℕ) (hd : ∀ i,0<(inputs i).den.eval v) (K : ℕ)
    (hk : (inputs 4).eval v=(K:ℚ)) (axial : Bool) (t : Kind) :
    let e := formulaWords inputs (parameterFormula axial t)
    0<e.den.eval v ∧ e.eval v=(if axial then axis K t else angle K t) := by
  sorry


theorem occurrence_precision_words (inputs : Fin 8 → RatioExpr I) (v : I → ℕ) (hd : ∀ i,0<(inputs i).den.eval v)
    (N m M : ℕ) (g : ℚ) (n : (inputs 0).eval v=(N:ℚ)) (a : (inputs 1).eval v=(m:ℚ)) (z : (inputs 2).eval v=(M:ℚ))
    (gap : (inputs 3).eval v=g) :
    let K := chainCount reductionScaleConstant N g
    let ε := portTolerance m M (chainScale K) g
    ((formulaWords inputs chainCountFormula).ceilWord.eval v=K) ∧
    ((inputs 4).eval v=(K:ℚ) →
      (portTolerance m M (chainScale K) g=1/(2:ℚ)^tolerancePower ((formulaWords inputs firstPrecision).eval v)) ∧
      ((inputs 5).eval v=1/ε → tolerancePower ((formulaWords inputs secondPrecision).eval v)=tolerancePower (200/(ε/(K+1))))) := by
  sorry

end HYM072.OccurrenceTiles
