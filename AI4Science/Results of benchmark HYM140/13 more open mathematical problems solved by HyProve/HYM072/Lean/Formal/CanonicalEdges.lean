import Formal.GraphMapReader
import Formal.BoundedFamily
import Formal.PortDyadicWords
import Formal.GraphDecision
import Formal.PortableFormula
import Formal.BooleanMaps
import Formal.ListAccess
namespace HYM072.PolynomialMaps
open Encoding
def edgeIn (e : EdgeLabel) (es : List EdgeLabel) := decide (e∈es)
def rankAccepted (z : GraphWire) (i : ℕ) := decide (i/z.1≠i%z.1 ∧ (i/z.1,i%z.1)∈z.2.1)
def graphRanks (z : GraphWire) := (List.range (z.1*z.1)).filter (rankAccepted z)
def rankAt (z : GraphWire) (i : Fin (graphOn z.1 z.2.1).edges.card) := (finProdFinEquiv (edgeListing _ i).val).val

end HYM072.PolynomialMaps
