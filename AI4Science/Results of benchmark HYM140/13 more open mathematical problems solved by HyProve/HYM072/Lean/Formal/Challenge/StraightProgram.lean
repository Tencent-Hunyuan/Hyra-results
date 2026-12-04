import Formal.StraightProgram

namespace HYM072
namespace RegisterAction
open BitArithmetic StackProgram Encoding Polynomial
variable {R : Type} [DecidableEq R]

theorem instruction_program (op : Instruction R) : ∃ a P,Implements a (fun s => op.eval s) P := by
  sorry


theorem straight_program (ops : List (Instruction R)) : ∃ a P,Implements a (straightEval ops) P := by
  sorry

end RegisterAction
end HYM072
