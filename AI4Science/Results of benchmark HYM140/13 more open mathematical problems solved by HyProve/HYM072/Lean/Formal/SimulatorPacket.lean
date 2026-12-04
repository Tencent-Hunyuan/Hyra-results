import Formal.FractionPacket
import Formal.InputPrefix
import Formal.CheckedReduction

namespace HYM072
namespace PromiseKarp
open Encoding ParserStage BitArithmetic

/-- Data returned by the graph simulator before the wrapper computes either threshold. -/
structure GraphSimulation where
  qubits : ℕ
  edges : List EdgeLabel
  offset : Fraction
  scale : Fraction
  error : Fraction

def GraphSimulation.prefix (s : GraphSimulation) := unarySize s.qubits++edgeField.list.write s.edges
def GraphSimulation.bits (s : GraphSimulation) := s.offset.bits++s.scale.bits++s.error.bits++s.prefix

def GraphSimulation.params (s : GraphSimulation) (z : OccWire) : AffinePort → Fraction
  | .lower => z.2.2.2.1
  | .upper => z.2.2.2.2
  | .offset => s.offset
  | .scale => s.scale
  | .error => s.error

def supportPrefix (c : Cursor) : Option Cursor := ((HeaderStage.header c).bind (listStep false)).bind (listStep true)

end PromiseKarp
end HYM072
