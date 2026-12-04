import Formal.LongDivision

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem binary_quotient_remainder (x d : List Bool) (hd : 0<value d) :
    value (divideDigits x d).1=value x/value d ∧ value (divideDigits x d).2=value x%value d := by
  sorry


theorem division_output_sizes (x d : List Bool) :
    (divideDigits x d).1.length=x.length ∧ (divideDigits x d).2.length≤d.length+x.length := by
  sorry


theorem binary_division_execution (x d out : List Bool) (v : Control Bool) :
    let qr := divideDigits x d
    Within divide ⟨v,mulTapes d x [] [] [] [] [] [] out⟩ (500*(x.length+d.length+2)^2)
      ⟨packBit none,mulTapes d qr.1 [] qr.2 [] [] [] [] out⟩ := by
  sorry

end BitArithmetic
end HYM072
