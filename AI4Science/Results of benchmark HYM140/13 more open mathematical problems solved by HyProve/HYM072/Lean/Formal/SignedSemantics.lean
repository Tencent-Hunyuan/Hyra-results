import Formal.SignedPacket
import Formal.PinSemantics
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows
def weightValue (k : Kind) (w : ℚ) (d : ℕ) : ℚ :=
  match k with
  | .single => |w| | .old => max w 0
  | .mediator => isingField (max (-w) 0) d
  | .left | .right => isingCoupling (max (-w) 0) d
end HYM072.SignedTotals
