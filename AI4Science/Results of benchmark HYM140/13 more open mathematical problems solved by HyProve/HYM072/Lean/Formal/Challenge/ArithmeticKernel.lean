import Formal.ArithmeticKernel

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem kernel_value_and_size (op : Operation) (x y : List Bool) :
    value (op.result x y)=op.apply (value x) (value y) ∧ (op.result x y).length≤3*(x.length+y.length+1) := by
  sorry


theorem arithmetic_kernel_execution (op : Operation) (x y out : List Bool) :
    Within op.kernel ⟨packBit none,initial x y out⟩ (600*(x.length+y.length+2)^2)
      ⟨packBit none,initial [] [] (op.result x y++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
