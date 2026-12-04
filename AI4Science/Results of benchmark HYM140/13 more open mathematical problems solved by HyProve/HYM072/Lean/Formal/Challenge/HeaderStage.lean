import Formal.HeaderStage

namespace HYM072
namespace HeaderStage
open ParserStage LabelReader StackProgram BitArithmetic Encoding Polynomial

theorem value_of_binary_size (n : ℕ) : value n.bits=n := by
  sorry


theorem raw_header_stage : Nonempty (Stage header) := by
  sorry

end HeaderStage
end HYM072
