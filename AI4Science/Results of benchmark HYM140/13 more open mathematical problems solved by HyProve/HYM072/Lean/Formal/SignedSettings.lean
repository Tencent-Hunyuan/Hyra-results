import Formal.SignedBudget
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows
def setScale := storeUInt (.aux .tmp) (.aux .scale) (by decide : (Reg.aux Aux.tmp:R)≠.aux .scale) scaleWord
def headerLimits (z : WeightedWire) := (fracLimit z false).bits++(fracLimit z true).bits
def beginEmit : List (Instruction R) :=
  [.format (.aux .threshold) (.append (limitWords false).layout (limitWords true).layout),
   .assign (.aux .leftOut) (.constant []),.assign (.aux .rightOut) (.constant []),
   .assign (.aux .label) (.constant []),.assign (.aux .out) (.constant []),
   .assign (.aux .total) (.constant (wordNat 0)),.assign .text (.input (.aux .source)),.uint .text .count (by decide)]
def emitBase (z : WeightedWire) : Base
  | .threshold => headerLimits z | .leftOut | .rightOut | .label | .out => []
  | .total => wordNat 0 | k => scaledBase z k
end HYM072.SignedTotals
