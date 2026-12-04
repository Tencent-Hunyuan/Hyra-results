import Formal.Clock
import Formal.AffineResources
import Model

namespace HYM072
namespace PromiseKarp
open Turing

/-- The runtime assumption for a simulator applies only to its admissible inputs. -/
structure Simulator (admissible : Bits → Prop) (f : Bits → Bits) (time : Bits → ℕ)
    extends TM2ComputableAux Bool Bool where
  runs : ∀ w, admissible w → TM2OutputsInTime tm (w.map inputAlphabet.symm)
    (some ((f w).map outputAlphabet.symm)) (time w)

def chain (f : ℕ → Bits → Bits) : ℕ → Bits → Bits
  | 0 => id
  | i+1 => f i ∘ chain f i

def gap (x : EnergyWindow) := x.upper-x.lower

end PromiseKarp
end HYM072
