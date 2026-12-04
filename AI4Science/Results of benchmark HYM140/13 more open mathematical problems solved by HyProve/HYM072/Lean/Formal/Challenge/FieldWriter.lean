import Formal.FieldWriter

namespace HYM072
namespace BitArithmetic
open StackProgram Polynomial Encoding
variable {I : Type} [DecidableEq I]

theorem field_layout_polynomial (f : FieldLayout I) : Nonempty (FieldWriter I f.write) := by
  sorry

end BitArithmetic
end HYM072
