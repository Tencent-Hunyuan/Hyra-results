import Formal.BinaryCounter

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem binary_decrement (x : List Bool) (v : Control Bool) :
    ∃ y : List Bool, y.length=x.length ∧
      (value x>0 → value y+1=value x) ∧
      Executes decrement ⟨v,tapes x [] [] []⟩ (8*x.length+6)
        ⟨(decide (value x=0),none,none),tapes y [] [] []⟩ := by
  sorry

end BitArithmetic
end HYM072
