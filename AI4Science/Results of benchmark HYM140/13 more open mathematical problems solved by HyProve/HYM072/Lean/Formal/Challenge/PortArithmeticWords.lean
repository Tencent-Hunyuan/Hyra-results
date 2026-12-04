import Formal.PortArithmeticWords

namespace HYM072.BitArithmetic
open Encoding Polynomial

theorem reciprocal_words (a : RatioExpr I) (v : I → ℕ) (hd : 0<a.den.eval v) :
    0<a.reciprocal.den.eval v ∧ a.reciprocal.eval v=(a.eval v)⁻¹ := by
  sorry


theorem ceiling_words (a : RatioExpr I) (v : I → ℕ) (hd : 0<a.den.eval v) :
    a.ceilWord.eval v=⌈a.eval v⌉₊ := by
  sorry


theorem compiled_rational_formula (inputs : Fin 8 → RatioExpr I) (v : I → ℕ)
    (den : ∀ i,0<(inputs i).den.eval v) (a : OffsetFormula) :
    0<(formulaWords inputs a).den.eval v ∧ (formulaWords inputs a).eval v=a.value (fun i => (inputs i).eval v) := by
  sorry

end HYM072.BitArithmetic
