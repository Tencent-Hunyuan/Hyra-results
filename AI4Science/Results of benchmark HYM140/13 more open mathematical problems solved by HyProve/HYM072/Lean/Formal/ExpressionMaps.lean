import Formal.PortableFormula
import Formal.BooleanMaps
import Formal.ListAccess
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
def inputBound : Expr ℕ→ℕ
  | .const _ => 0
  | .input i => i
  | .neg a => inputBound a
  | .bin _ a b => max (inputBound a) (inputBound b)
end HYM072.PortableFormula
