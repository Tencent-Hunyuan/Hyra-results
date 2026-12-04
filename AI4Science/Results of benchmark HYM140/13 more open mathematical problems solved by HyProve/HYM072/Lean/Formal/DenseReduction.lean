import Formal.DenseSemantics
import Formal.DecisionProblems
namespace HYM072.DenseRows
open Encoding Polynomial
def generalIsingProblem (P : ℕ[X]) (s : Bool) (w : Bits) := ∃ z : TIMWire,timField.decode w=some z ∧
  z.admissible (P.eval w.length)=true ∧ side s z.energy z.lower z.upper
end HYM072.DenseRows
