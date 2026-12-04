import Formal.BinaryDifference

namespace HYM072
namespace BitArithmetic
open StackProgram

def counterExchange : Allocation Slot Slot where
  slot
    | .left => .output
    | .output => .left
    | i => i
  source
    | .output => some .left
    | .left => some .output
    | i => some i
  lookup := by intro j k; cases j <;> cases k <;> decide

/-- Decrement in the original register and return the borrow bit, including on zero. -/
def decrement : Cmd Bool :=
  .seq (.op (.load (fun _ => (true,none,none))))
    (.seq (scan binaryDifference) (drainReverse.allocate counterExchange))

end BitArithmetic
end HYM072
