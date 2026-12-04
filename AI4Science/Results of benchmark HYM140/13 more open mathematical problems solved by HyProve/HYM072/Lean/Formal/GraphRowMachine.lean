import Formal.RowResources
import Formal.SectionMachine
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles
def afterPairRows (z : OccWire) :=
  cursor (recordBase true z.1 (countK z) (outerExp z) (codeBank z) z.2.2.1) (thresholds z)
def afterAllRows (z : OccWire) :=
  cursor (recordBase false z.1 (countK z) (outerExp z) (afterPairRows z) (oneLabels z.2.1)) (rightList z)
def finalRows (z : OccWire) := cursor (afterAllRows z) []
end HYM072.AssemblyInput
