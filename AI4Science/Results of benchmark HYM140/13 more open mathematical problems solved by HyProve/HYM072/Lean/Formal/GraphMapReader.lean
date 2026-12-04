import Formal.BoundedFamily
import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
namespace HYM072.PolynomialMaps
open Encoding
def graphFormat : Format := ⟨GraphWire,graphField.write⟩
def fractionFormat : Format := ⟨Fraction,Fraction.bits⟩
def edgelabel := natural.pair natural
def graphSuffix (z : GraphWire) (i : ℕ) := (z.2.1.drop i).flatMap edgeField.write++(z.2.2.1.bits++z.2.2.2.bits)
end HYM072.PolynomialMaps
