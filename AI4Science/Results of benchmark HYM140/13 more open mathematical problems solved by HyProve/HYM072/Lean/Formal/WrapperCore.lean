import Formal.SimulatorReduction
import Formal.BitGuard
namespace HYM072.PromiseKarp
open Encoding

def parameterFields (s : GraphSimulation) (low high : Fraction) : BitArithmetic.AffinePort → Fraction :=
  s.params (0,[],[],low,high)

def PacketOutput (enc : T → Bits) (low high : T → Fraction) (post : Bits → Bits) (z : T) (s : GraphSimulation) :=
  ∃ a b : Fraction,a.value=s.offset.value+s.scale.value*(low z).value+s.error.value ∧
    b.value=s.offset.value+s.scale.value*(high z).value-s.error.value ∧
    post (enc z++s.bits)=graphField.write (s.qubits+(enc z++s.bits).length,s.edges,a,b)

end HYM072.PromiseKarp
