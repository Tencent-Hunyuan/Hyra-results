import Formal.WeightFields
import Formal.RepeatWriter
namespace HYM072.WeightSummary
open RegisterAction WeightedRecords Encoding BitArithmetic

def dest (p : Bool) : Aux := if p then .rightOut else .leftOut
def tally (b : Base) (p : Bool) (n : ℕ) (acc : Bits) :=
  Function.update (Function.update b .total (payload n).reverse) (dest p) acc
def labels (p : Bool) : FieldLayout R :=
  if p then .append (.uint (.input .u)) (.uint (.input .v)) else .uint (.input .u)
def repeatPrep (p : Bool) : List (Instruction R) :=
  [.assign (.aux .times) rExpr,.format (.aux .tmp) (.uint (.bin .add (.input (.aux .total)) (.input (.aux .times)))),
   .uint (.aux .tmp) (.aux .total) (by decide),.format (.aux .label) (labels p)]
def repeatClean : List (Instruction R) := [.pour (.aux .label) [] (by simp) (by simp)]
def expandedCount (s : ℕ) (xs : List Entry) := (xs.map (fun e => repeats s e.1.value)).sum
def expandedBytes (p : Bool) (s : ℕ) (xs : List Entry) :=
  xs.flatMap (fun e => copiesOf (labelBytes p e.2) (repeats s e.1.value))
end HYM072.WeightSummary
