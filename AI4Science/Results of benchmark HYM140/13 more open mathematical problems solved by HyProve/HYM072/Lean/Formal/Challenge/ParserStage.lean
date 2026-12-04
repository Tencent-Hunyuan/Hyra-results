import Formal.ParserStage

namespace HYM072
namespace ParserStage
open StackProgram LabelReader Polynomial

theorem stage_composition (f g : Cursor → Option Cursor) (a : Stage f) (b : Stage g) :
    Nonempty (Stage (fun c => (f c).bind g)) := by
  sorry

end ParserStage
end HYM072
