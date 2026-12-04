import Formal.CopyEdges
namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding

def beforeBlock : List (Instruction Reg) :=
  [.assign .text (.input (.aux .source)),.assign .remaining (.input (.aux .edgeCount))]
def afterBlock : List (Instruction Reg) :=
  [.assign .offset (.bin .add (.input .offset) (.input (.aux .size)))]

def offsets (stride : Bits) : ℕ → Bits
  | 0 => []
  | j+1 => sumDigits (offsets stride j) stride false

def blocks (stride : ℕ) (es : List EdgeLabel) (k : ℕ) :=
  (List.range k).flatMap (fun j => encoded (j*stride) es)

end CopyEdges
end HYM072
