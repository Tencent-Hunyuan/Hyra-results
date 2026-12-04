import Formal.WeightFields
import Formal.BitGuard
namespace HYM072.WeightSummary
open Encoding Polynomial
def permitted (rb rg : Polynomial ℚ) (w : Bits) :=
  (weightedField.decode w).any (fun z => admissibleWeights z w.length (rb.eval (w.length:ℚ)) (rg.eval (w.length:ℚ)))
end HYM072.WeightSummary
