import Formal.PinCells
import Formal.RepeatWriter
namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords

def keptFields (z : WeightedWire) := (singles (fieldsIn z)).map fun e => (e.1,e.2.1)
def pinFields (n W m : ℕ) := (List.range m).map fun j => (integerField W,n+j)
def crossBonds (z : WeightedWire) := (singles (fieldsIn z)).mapIdx (crossRecord z.1)
def encodedOutput (z : WeightedWire) (L : ℕ) : WeightedWire :=
  let m := numActive z
  if m=0 then z else
  (z.1+m+inputSize z,keptFields z++pinFields z.1 (weightAt z L) m,
   z.2.2.1++crossBonds z,outThreshold z L false,outThreshold z L true)

def pinBody (z : WeightedWire) (L : ℕ) : Bits :=
  uint (2*numActive z)++leftBytes (fieldsIn z)++pinPrefix z.1 (weightAt z L) (numActive z)++
  uint (z.2.2.1.length+numActive z)++z.2.2.1.flatMap (code true)++crossBytes z.1 (fieldsIn z)++newLimits z L

def prependCount (e : WordExpr R) : List (Instruction R) :=
  [.format (.aux .label) (.uint e),.pour (.aux .label) [.aux .tmp] (by decide) (by decide),
    .pour (.aux .tmp) [.aux .out] (by decide) (by decide)]
def collectBody : List (Instruction R) :=
  [.assign (.aux .out) (.input (.aux .threshold)),
   .pour (.aux .rightOut) [.aux .out] (by decide) (by decide),
   .pour (.aux .label) [.aux .out] (by decide) (by decide)] ++
   prependCount (.bin .add (.input (.aux .pairs)) (.input (.aux .total))) ++
   [.pour (.aux .leftOut) [.aux .out] (by decide) (by decide)] ++
   prependCount (.bin .mul (.numeral 2) (.input (.aux .total))) ++
   [.assign .count (.bin .lt (.input (.aux .total)) (.numeral 1))]
def recoverBody : List (Instruction R) := [.assign (.aux .out) (.input (.aux .source))]
def nodeWord : WordExpr R := .bin .add (.input (.aux .times)) (.bin .add (.input (.aux .total))
  (.bin .mul (.input (.aux .size)) (.bin .lt (.numeral 0) (.input (.aux .total)))))
def startUnary : List (Instruction R) := [.push (.aux .out) false,.assign (.aux .label) (.constant [true]),.assign .count nodeWord]

end HYM072.PinRows
