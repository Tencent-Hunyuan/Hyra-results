import Formal.InputPrefix
import Formal.GuardedMachine
import Formal.ParserDecision
import Formal.PromiseKarp
import Formal.BinaryTransfer

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitGuard
open BitArithmetic StackProgram
inductive Slot | input | reverse | flag | output deriving DecidableEq,Fintype
def shift : Program Slot (Control Bool) := .seq (pour .input [.reverse])
  (.seq (.op (.pop .reverse (fun _ b => packBit b))) (.seq (.op (.push .flag (fun v => v.2.1.getD false)))
    (.seq (pour .reverse [.output]) (pour .flag [.output]))))
def tapes (w r f o : Bits) : Slot → Bits
  | .input => w | .reverse => r | .flag => f | .output => o
end BitGuard
end HYM072
