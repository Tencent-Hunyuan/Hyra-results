import Formal.SignedTotals
import Formal.PinInputMachine
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows
def firstSum (z : WeightedWire) := accum zero false (fieldsIn z)
def initialBase (z : WeightedWire) := store (firstRows z) zero
def massBase (z : WeightedWire) := store (firstRows z) (complete z)
def resetSums : List (Instruction R) :=
  [.assign (.aux .leftOut) (.constant (wordNat 0)),.assign (.aux .rightOut) (.constant (wordNat 0)),
   .assign (.aux .total) (.constant (wordNat 1))]
end HYM072.SignedTotals
