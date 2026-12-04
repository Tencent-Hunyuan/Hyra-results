import Formal.CoinCircuitSize
import Formal.InPlaceCircuit
namespace HYM072
namespace CoinTable
open Circuit
def initialWires (q : CoinConfig R) : State := fun j =>
  if h : j<R+3 then coinConfigBits q ⟨j,h⟩ else false

def physicalGate (T : CoinTable (2^R)) (q : CoinConfig R) : CoinConfig R :=
  configFromBits R (fun j => run T.reversibleProgram (initialWires q) j.val)
end CoinTable
end HYM072
