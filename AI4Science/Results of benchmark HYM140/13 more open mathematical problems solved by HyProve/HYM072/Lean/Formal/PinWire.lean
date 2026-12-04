import Formal.WeightedListing
import Formal.RegisterPaulis
import Formal.TransverseSystem
namespace HYM072
def pinWire {n : ℕ} (p : PauliListing n) (a b B : ℚ) : WeightedWire :=
  let m := p.fields.length
  let W := commonPinWeight m B ((b-a)/8)
  let th := transverseThresholds m a b W
  (pinListing p W).wire th.1 th.2
end HYM072
