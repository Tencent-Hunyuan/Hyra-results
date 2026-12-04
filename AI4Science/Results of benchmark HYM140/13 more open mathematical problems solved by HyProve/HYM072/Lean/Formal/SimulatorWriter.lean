import Formal.GraphRowMachine
import Formal.AssemblyTotals
import Formal.SimulatorPacket
import Formal.RepeatWriter
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PromiseKarp
def scalarLayout : FieldLayout R := .append shiftRatio.layout (.append alphaRatio.layout errorRatio.layout)
def totalNodes (z : OccWire) := initialBoundary z (countK z) (outerExp z)+N z
def graphEdges (z : OccWire) := wireRowList z (countK z) (outerExp z)
def countedBank (z : OccWire) := Function.update (finalRows z) (workKey .total) (wordNat (totalNodes z))
def packetBank (z : OccWire) := Function.update (countedBank z) (workKey .num) (wordNat (graphEdges z).length)
def packetFraction (b : Bank) (e : RatioExpr R) : Fraction :=
  if h : 0<e.den.eval (vbank b) then e.toFraction (vbank b) h else fractionOf 0
def numericSimulation (z : OccWire) : GraphSimulation := ⟨totalNodes z,graphEdges z,
  packetFraction (packetBank z) shiftRatio,packetFraction (packetBank z) alphaRatio,packetFraction (packetBank z) errorRatio⟩
def packFront (layout : FieldLayout R) : List (Instruction R) := [
  .format .tmp layout,.assign (work .q) (.constant []),.pour .tmp [work .q] (by decide) (by decide),
  .assign (work .result) (.constant []),.pour (work .edgeBuffer) [work .result] (by decide) (by decide),
  .pour (work .chainBuffer) [work .result] (by decide) (by decide),
  .format .tmp (.uint (.input (work .num))),.assign (work .r) (.constant []),.pour .tmp [work .r] (by decide) (by decide),
  .pour (work .r) [work .result] (by decide) (by decide),.push (work .result) false,
  .assign (work .p) (.constant [true]),.assign .clock (.input (work .total))]
def finishPack : List (Instruction R) := [.pour (work .q) [work .result] (by decide) (by decide)]
end HYM072.AssemblyInput
