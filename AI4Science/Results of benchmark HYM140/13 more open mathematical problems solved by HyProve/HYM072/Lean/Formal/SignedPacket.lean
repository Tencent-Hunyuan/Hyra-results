import Formal.SignedLists
import Formal.RegisterStages
import Formal.RepeatWriter
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows

def midBase (z : WeightedWire) := progress false (emitBase z) z.1 (scaleAt z) (fieldsIn z)
def lastBase (z : WeightedWire) := progress true (midBase z) z.1 (scaleAt z) z.2.2.1
def singlesOf (xs : List Entry) := xs.map fun e => (e.1,e.2.1)
def rowList (k : Kind) (z : WeightedWire) := (if k.inputPair then z.2.2.1 else fieldsIn z).mapIdx (k.record z.1 (scaleAt z))
def signedOutput (z : WeightedWire) : WeightedWire :=
  (z.1+z.2.2.1.length+inputSize z,singlesOf (rowList .single z++rowList .mediator z),
    rowList .old z++rowList .left z++rowList .right z,fracLimit z false,fracLimit z true)
def wireBody (z : WeightedWire) : Bits :=
  let ws := fun k => (rowList k z).flatMap (code k.outputPair)
  uint (z.2.1.length+z.2.2.1.length)++ws .single++ws .mediator++uint (3*z.2.2.1.length)++
    ws .old++ws .left++ws .right++headerLimits z

def countPrefix (q : WordExpr R) : List (Instruction R) :=
  [.format (.aux .tmp) (.uint q),.pour (.aux .tmp) [.aux .out] (by decide) (by decide),
   .pour (.aux .out) [.aux .threshold] (by decide) (by decide)]
def signedNodeWord : WordExpr R := .bin .add (.bin .add (.input (.aux .times)) (.input (.aux .pairs))) (.input (.aux .size))
def collectRows : List (Instruction R) :=
  [.assign .count signedNodeWord,.pour (.aux .out) [.aux .threshold] (by decide) (by decide),
   .pour (.aux .label) [.aux .threshold] (by decide) (by decide),.pour (.aux .rightOut) [.aux .threshold] (by decide) (by decide)] ++
  countPrefix (.bin .mul (.numeral 3) (.input (.aux .pairs))) ++
  [.pour (.aux .leftOut) [.aux .threshold] (by decide) (by decide)] ++
  countPrefix (.bin .add (.input (.aux .singles)) (.input (.aux .pairs))) ++
  [.push (.aux .threshold) false,.assign (.aux .label) (.constant [true])]
def collected (z : WeightedWire) : Base
  | .threshold => false::wireBody z | .out | .rightOut | .leftOut | .tmp => []
  | .label => [true] | k => lastBase z k
def ready (z : WeightedWire) := clean (collected z) (thresholds z)
  (signedNodeWord.digits (clean (lastBase z) (thresholds z) []))
end HYM072.SignedTotals
