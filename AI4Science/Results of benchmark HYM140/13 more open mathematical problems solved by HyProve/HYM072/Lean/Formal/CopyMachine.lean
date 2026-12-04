import Formal.CopyPacket
import Formal.GraphPrecheck
namespace HYM072
namespace CopyEdges
open Encoding RegisterAction BitArithmetic

def unaryPrefix : Action Reg :=
  (Action.primitive (.op (.push (Reg.aux .output) (fun _ => true)))).counted .remaining

end CopyEdges
end HYM072
