import Formal.SimulatorWriter
import Formal.SimulatorReduction
namespace HYM072.AssemblyInput
open Encoding PromiseKarp
def rawPacket (P : Polynomial ℚ) (w : Bits) : GraphSimulation :=
  match sourceData P w with
  | some z => numericSimulation z
  | none => ⟨2,[],fractionOf 0,fractionOf 1,fractionOf 0⟩
end HYM072.AssemblyInput
