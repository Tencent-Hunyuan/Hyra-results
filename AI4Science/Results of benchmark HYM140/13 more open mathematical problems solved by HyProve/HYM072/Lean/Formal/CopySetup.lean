import Formal.CopyBlocks
import Formal.SourceGap
namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding

def copyExpr (K r : ℕ) : WordExpr Reg :=
  .bin .mul (.numeral K) ((WordExpr.bin .add (.numeral 1) (.input (.aux .size))).power r)

def measureInput : List (Instruction Reg) :=
  [.assign (.aux .temp) (.input .text),.length (.aux .temp) (.aux .size) (by decide)]

def prepareCopies (K r : ℕ) : List (Instruction Reg) :=
  [.assign (.aux .copies) (copyExpr K r),.assign (.aux .rounds) (.input (.aux .copies)),
   .skipUnary .text,.uint .text (.aux .edgeCount) (by decide),.assign (.aux .source) (.input .text)]

def graphBytes (z : GraphWire) := graphField.write z
def graphTail (z : GraphWire) := z.2.2.1.bits++z.2.2.2.bits
def edgeSource (z : GraphWire) := z.2.1.flatMap edgeField.write++graphTail z
def initialStore (z : GraphWire) : Data := Function.update (fun _ => []) .text (graphBytes z)
def measured (z : GraphWire) : Data := store (fun i => if i=.size then (graphBytes z).length.bits else []) (graphBytes z) [] [] []
def copiesWord (K r : ℕ) (z : GraphWire) := (copyExpr K r).digits (measured z)
def copyBase (K r : ℕ) (z : GraphWire) : Aux → Bits
  | .size => (graphBytes z).length.bits
  | .source => edgeSource z
  | .edgeCount => (payload z.2.1.length).reverse
  | .copies | .rounds => copiesWord K r z
  | _ => []

end CopyEdges
end HYM072
