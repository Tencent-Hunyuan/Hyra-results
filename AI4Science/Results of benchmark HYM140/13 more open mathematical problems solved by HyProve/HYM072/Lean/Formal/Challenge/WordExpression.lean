import Formal.WordExpression

namespace HYM072
namespace BitArithmetic
open StackProgram Polynomial
variable {I : Type} [DecidableEq I]

theorem word_expression_correct (e : WordExpr I) (x : I → List Bool) (L : ℕ) (bound : ∀ i,(x i).length≤L)
    (out : List Bool) :
    value (e.digits x)=e.eval (fun i => value (x i)) ∧ (e.digits x).length≤e.bounds.1.eval L ∧
    Within e.program ⟨packBit none,bank x out⟩ (e.bounds.2.eval L) ⟨packBit none,bank x (e.digits x++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
