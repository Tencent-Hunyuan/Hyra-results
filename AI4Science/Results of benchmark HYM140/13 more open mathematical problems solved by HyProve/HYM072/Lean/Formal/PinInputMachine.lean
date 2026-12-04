import Formal.PinSections
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary

def firstRows (z : WeightedWire) : Base := Function.update (summarized z 0) .times (wordNat z.1)
def fieldsIn (z : WeightedWire) := liftedSingles z.2.1
def middleRows (z : WeightedWire) := afterSingles (firstRows z) z.1 (fieldsIn z)
def readRows (z : WeightedWire) := BondBase (middleRows z) z.2.2.1
def numActive (z : WeightedWire) := (singles (fieldsIn z)).length
def sectionLength : List (Instruction R) :=
  [.assign .text (.input (.aux .source)),.assign (.aux .tmp) (.input (.aux .source)),
   .length (.aux .tmp) (.aux .times) (by decide)]
def beforeFields : List (Instruction R) := sectionLength ++
  storeUInt (.aux .tmp) (.aux .times) (by decide : (Reg.aux Aux.tmp : R)≠.aux .times)
    (.bin .sub (.bin .sub (.input (.aux .size)) (.input (.aux .times))) (.numeral 1)) ++
  [.assign (.aux .total) (.constant (wordNat 0)),.uint .text .count (by decide)]
def beforeBonds : List (Instruction R) := [.uint .text .count (by decide)]
end HYM072.PinRows
