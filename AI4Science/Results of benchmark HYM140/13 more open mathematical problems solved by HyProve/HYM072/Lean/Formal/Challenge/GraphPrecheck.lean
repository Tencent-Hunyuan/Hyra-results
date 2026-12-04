import Formal.GraphPrecheck

namespace HYM072
namespace ParserStage
open Polynomial Encoding Turing

theorem graph_precheck_machine (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => [graphAdmitted Q w])) := by
  sorry

end ParserStage
end HYM072
