import Formal.ReversibleCircuit
namespace HYM072.Circuit
def Gate.Uses (i : ℕ) : Gate→Prop
  | .flip t => i=t
  | .controlled a t => i=a ∨ i=t
  | .toffoli a b t => i=a ∨ i=b ∨ i=t

def xorAt (o : ℕ) (b : Bool) (s : State) : State := fun j => if j=o then s j ^^ b else s j
end HYM072.Circuit
