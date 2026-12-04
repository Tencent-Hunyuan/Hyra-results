import Formal.WeightSummary
namespace HYM072.WeightSummary
open WeightedRecords RegisterAction Encoding BitArithmetic
def inputSize (z : WeightedWire) := (weightedField.write z).length
def thresholds (z : WeightedWire) := z.2.2.2.1.bits++z.2.2.2.2.bits
def rightSection (z : WeightedWire) := WeightReader.pairs.list.write z.2.2.1++thresholds z
def sectionBytes (z : WeightedWire) := WeightReader.singles.list.write z.2.1++rightSection z

def startBase (z : WeightedWire) : Base
  | .size => (inputSize z).bits | .source => sectionBytes z | .valid => [true] | _ => []

def prepare : List (Instruction R) :=
  [.assign (.aux .tmp) (.input .text),.length (.aux .tmp) (.aux .size) (by decide),.skipUnary .text,
   .assign (.aux .source) (.input .text),.assign (.aux .valid) (.constant [true])]

def afterSection (b : Base) (dest : Aux) (xs : List Entry) (rb : ℚ) (bit : Bool) :=
  flags (withCount b dest xs.length) (bit && xs.all (weightOK rb))

def firstOK (z : WeightedWire) (rb : ℚ) := (liftedSingles z.2.1).all (weightOK rb)
def middleBase (z : WeightedWire) (rb : ℚ) := afterSection (startBase z) .singles (liftedSingles z.2.1) rb true
def finalBase (z : WeightedWire) (rb : ℚ) := afterSection (middleBase z rb) .pairs z.2.2.1 rb (firstOK z rb)

end HYM072.WeightSummary
