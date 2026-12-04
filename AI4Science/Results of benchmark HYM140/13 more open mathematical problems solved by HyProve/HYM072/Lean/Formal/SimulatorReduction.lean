import Formal.SimulatorPacket
import Formal.GraphLabels
import Formal.Affine

namespace HYM072
namespace PromiseKarp
open Encoding Polynomial
def emptyTarget := graphField.write (2,[],fractionOf 0,fractionOf 1)

noncomputable def wrapperPromise (P A : Polynomial ℚ) : Polynomial ℚ := 2*(1+P)*(1+A)

noncomputable def GraphSimulation.graphEnergy (s : GraphSimulation) (h : Interaction) := matrixGround (graphOp h (graphOn s.qubits s.edges))

def GraphSimulation.models (s : GraphSimulation) (h : Interaction) (E : ℝ) (g inv : ℚ) : Prop :=
  s.edges.Nodup ∧ (∀ e∈s.edges,validPair s.qubits e) ∧ 1/inv≤s.scale.value ∧
  0≤s.error.value ∧ s.error.value≤s.scale.value*g/8 ∧
  |s.graphEnergy h-((s.offset.value:ℝ)+s.scale.value*E)|≤s.error.value

end PromiseKarp
end HYM072
