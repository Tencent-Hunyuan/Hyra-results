import Formal.ExpansionSections
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords

def expandedBody (z : WeightedWire) :=
  intField.list.write (repeatedLabels (outputScale z) z.2.1)++
    edgeField.list.write (repeatedLabels (outputScale z) z.2.2.1)++shiftedFields z

def packetProgram : List (Instruction R) :=
  [.assign (.aux .out) (.input (.aux .threshold)),
   .pour (.aux .rightOut) [.aux .out] (by decide) (by decide),
   .format (.aux .label) (.uint (.input (.aux .total))),
   .pour (.aux .label) [.aux .tmp] (by decide) (by decide),
   .pour (.aux .tmp) [.aux .out] (by decide) (by decide),
   .pour (.aux .leftOut) [.aux .out] (by decide) (by decide),
   .format (.aux .label) (.uint (.input (.aux .singles))),
   .pour (.aux .label) [.aux .tmp] (by decide) (by decide),
   .pour (.aux .tmp) [.aux .out] (by decide) (by decide),
   .push (.aux .out) false,.assign (.aux .label) (.constant [true]),
   .assign .count (.bin .add (.input (.aux .size)) (.bin .sub (.numeral 2) (.input (.aux .size))))]
end HYM072.WeightSummary
