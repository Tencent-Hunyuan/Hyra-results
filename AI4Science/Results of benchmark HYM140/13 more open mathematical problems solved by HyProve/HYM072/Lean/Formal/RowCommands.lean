import Formal.RowStream
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic OccurrenceTiles
inductive Origin | u | v | left | right
def originKey : Origin → Public
  | .u => workKey .u | .v => workKey .v | .left => workKey .left | .right => workKey .right
inductive RowCommand
  | one (t : Kind) (site : Origin)
  | clamps (site : Origin)
  | seq (front back : RowCommand)
def RowCommand.jobs (K : ℕ) (b : Bank) : RowCommand → List Job
  | .one t s => [(t,value (b (originKey s)))]
  | .clamps s => List.replicate K (.clamp,value (b (originKey s)))
  | .seq p q => jobs K b p++jobs K b q
def pairCommand : RowCommand := .seq (.seq (.clamps .left) (.clamps .right)) (.seq (.one .left .u) (.one .right .v))
end HYM072.AssemblyInput
