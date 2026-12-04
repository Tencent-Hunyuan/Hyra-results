import Formal.OccurrenceDecision
import Formal.ParserTag
import Formal.GuardedMachine
import Formal.PromiseKarp

namespace HYM072
namespace PromiseKarp
open Polynomial Encoding

def sourceData (Q : Polynomial ℚ) (w : Bits) := checkedOccurrence (fun n => Q.eval (n:ℚ)) w

def simulatedGap (Q : Polynomial ℚ) (w : Bits) : ℚ :=
  (sourceData Q w).elim 1 (fun z => z.2.2.2.2.value-z.2.2.2.1.value)

end PromiseKarp
end HYM072
