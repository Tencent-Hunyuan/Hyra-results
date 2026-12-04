import Formal.OccurrenceMachine
namespace HYM072.AssemblyInput
open Encoding PromiseKarp
def outputComparison (s : GraphSimulation) (z : OccWire) (y : GraphWire) :=
  N z≤y.1 ∧ s.edges=y.2.1 ∧ 0<s.scale.value ∧ s.error.value=s.scale.value*sourceGap z/16 ∧
  |wireGraphEnergy fixedInteraction y-((s.offset.value:ℝ)+(s.scale.value:ℝ)*occurrenceEnergy z)|≤s.error.value ∧
  y.2.2.1.value=s.offset.value+s.scale.value*z.2.2.2.1.value+s.error.value ∧
  y.2.2.2.value=s.offset.value+s.scale.value*z.2.2.2.2.value-s.error.value ∧
  y.2.2.2.value-y.2.2.1.value=7*s.scale.value*sourceGap z/8 ∧
  (occurrenceEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
  ((z.2.2.2.2.value:ℝ)≤occurrenceEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y)
end HYM072.AssemblyInput
