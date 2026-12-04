import Formal.BinaryProduct

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem sum_digits_size (x y : List Bool) : (sumDigits x y false).length≤max x.length y.length+1 := by
  sorry


theorem product_digits_size (x y : List Bool) : (productDigits x y).length≤x.length+2*y.length := by
  sorry


theorem product_digits_value (x y : List Bool) : value (productDigits x y)=value x*value y := by
  sorry


theorem binary_multiplication_execution (x y out : List Bool) (v : Control Bool) :
    Within multiply ⟨v,mulTapes x y [] [] [] [] [] [] out⟩ (500*(x.length+y.length+2)^2)
      ⟨packBit none,mulTapes x [] [] [] [] [] [] [] (productDigits x y++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
