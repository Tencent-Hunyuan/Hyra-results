import Formal.EdgeHistory
import Formal.OccurrenceDecision
import Formal.GuardedMachine
namespace HYM072
namespace ParserStage
open Encoding Polynomial

def graphBasics (Q : Polynomial ℚ) (w : Bits) : Option GraphWire := do
  let z ← graphField.decode w
  let good := z.2.1.all (fun e => decide (e.1<z.1 ∧ e.2<z.1 ∧ e.1≠e.2))
  if good && decide (1≤Q.eval (w.length:ℚ)*(z.2.2.2.value-z.2.2.1.value)) then some z else none

def graphPipeline (Q : Polynomial ℚ) (c : Cursor) : Option Cursor :=
  ((HeaderStage.header c).bind (listStep true)).bind (ThresholdReader.passes Q)

def graphAdmitted (Q : Polynomial ℚ) (w : Bits) := (graphBasics Q w).any (fun z => decide z.2.1.Nodup)

end ParserStage
end HYM072
