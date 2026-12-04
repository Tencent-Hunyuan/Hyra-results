import Formal.PinPacket
import Formal.PositiveTIM
namespace HYM072.PinRows
open WeightSummary Polynomial
def compiledWire (P : Polynomial ℕ) (z : WeightedWire) := encodedOutput z (P.eval (inputSize z))
end HYM072.PinRows
