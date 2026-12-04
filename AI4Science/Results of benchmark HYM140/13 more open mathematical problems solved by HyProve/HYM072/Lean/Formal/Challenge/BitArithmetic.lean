import Formal.BitArithmetic

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem binary_scan_execution (f : Transducer S) (x y rev out : List Bool) (v : Control S) :
    let w := max x.length y.length
    let r := scanned f w v.1 x y
    Executes (scan f) ⟨v,tapes x y rev out⟩ (5*w+3)
      ⟨(r.1,none,none),tapes [] [] (r.2.reverse++rev) out⟩ := by
  sorry


theorem drain_reverse_execution (xs out : List Bool) (v : Control S) :
    Executes drainReverse ⟨v,tapes [] [] xs out⟩ (3*xs.length+2)
      ⟨(v.1,none,none),tapes [] [] [] (xs.reverse++out)⟩ := by
  sorry


theorem scan_length (f : Transducer S) (w : ℕ) (s : S) (x y : List Bool) :
    (scanned f w s x y).2.length=w := by
  sorry


theorem sum_digits_value (x y : List Bool) (carry : Bool) :
    value (sumDigits x y carry)=value x+value y+carry.toNat := by
  sorry


theorem binary_addition_execution (x y out : List Bool) (carry : Bool) :
    Executes addition ⟨(carry,none,none),tapes x y [] out⟩ (8*max x.length y.length+8)
      ⟨(false,none,none),tapes [] [] [] (sumDigits x y carry++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
