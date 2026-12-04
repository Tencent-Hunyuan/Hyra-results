import Formal.OccurrenceDecision

namespace HYM072
namespace ParserStage
open Encoding Polynomial BitArithmetic Turing

theorem pairTail (n : ℕ) (w : Bits) :
    LabelList.residual true n w=validTail edgeField (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)) w := by
  sorry


theorem precheck_equal (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) (w : Bits) :
    (occurrencePipeline Q (initial w)).isSome=(checkedOccurrence (fun n => Q.eval (n:ℚ)) w).isSome := by
  sorry


theorem occurrence_precheck_stage (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) :
    Nonempty (Stage (occurrencePipeline Q)) := by
  sorry


theorem occurrence_precheck_machine (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => [(checkedOccurrence (fun n => Q.eval (n:ℚ)) w).isSome])) := by
  sorry

end ParserStage
end HYM072
