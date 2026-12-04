import Formal.QuotientKernel

namespace HYM072
namespace BitArithmetic
open StackProgram

local macro "tapes_eq" : tactic => `(tactic| (funext k; cases k <;> first | rfl | simp [mulTapes,prefixed,Function.update]))

theorem quotient_word_value_size (rem : Bool) (x y : List Bool) :
    value (quotientWord rem x y)=(if rem then value x%value y else value x/value y) ∧
    (quotientWord rem x y).length≤x.length+y.length+1 := by
  sorry


theorem quotient_kernel_execution (rem : Bool) (x y out : List Bool) :
    Within (quotientKernel rem) ⟨packBit none,mulTapes x y [] [] [] [] [] [] out⟩ (600*(x.length+y.length+2)^2)
      ⟨packBit none,mulTapes [] [] [] [] [] [] [] [] (quotientWord rem x y++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
