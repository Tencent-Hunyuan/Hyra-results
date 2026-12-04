import Formal.PinPromise
import Formal.Clock
namespace HYM072.PinRows
open Encoding
def noTransverse (z : WeightedWire) := ∀ e∈z.2.1,e.1.value=0
end HYM072.PinRows
