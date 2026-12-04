import Formal.InPlaceCircuit
namespace HYM072.Circuit
def Gate.control (f scratch : ℕ) : Gate→List Gate
  | .flip t => [.controlled f t]
  | .controlled a t => [.toffoli f a t]
  | .toffoli a b t => [.toffoli f a scratch,.toffoli scratch b t,.toffoli f a scratch]

def controlled (f scratch : ℕ) (gs : List Gate) : List Gate := gs.flatMap (Gate.control f scratch)
end HYM072.Circuit
