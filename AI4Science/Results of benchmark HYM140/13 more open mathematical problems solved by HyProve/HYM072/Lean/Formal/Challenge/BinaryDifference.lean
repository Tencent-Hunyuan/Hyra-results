import Formal.BinaryDifference

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem subtract_digits_value (x y : List Bool) (c : Bool) :
    let r := subtractDigits x y c
    value r.2+value y+c.toNat=value x+2^(max x.length y.length)*r.1.toNat ∧
      (r.1=true ↔ value x<value y+c.toNat) := by
  sorry


theorem compare_binary_stacks (x y out : List Bool) :
    let w := max x.length y.length
    let r := subtractDigits x y false
    Executes (scan binaryDifference) ⟨(false,none,none),tapes x y [] out⟩ (5*w+3)
      ⟨(decide (value x<value y),none,none),tapes [] [] r.2.reverse out⟩ := by
  sorry

end BitArithmetic
end HYM072
