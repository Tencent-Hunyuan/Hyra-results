import Formal.BitArithmetic
import Formal.FoldStack

namespace HYM072
namespace BitArithmetic
open StackProgram

def packBit (b : Option Bool) : Control Bool := (false,b,none)

def pushTo : List K → Program K (Control Bool)
  | [] => .op (.load id)
  | k::ks => .seq (.op (.push k (fun v => v.2.1.getD false))) (pushTo ks)

def pour (source : K) (destinations : List K) : Program K (Control Bool) :=
  foldStack source packBit (fun v => v.2.1.isSome) (pushTo destinations)

def prefixed [DecidableEq K] (ks : List K) (p : List Bool) (t : K → List Bool) : K → List Bool :=
  fun k => if k∈ks then p++t k else t k

end BitArithmetic
end HYM072
