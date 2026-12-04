import Formal.TileSchedule
import Formal.RawOccurrenceGraph
namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows AssemblyInput
def initialBoundary (z : OccWire) (K k : ℕ) :=
  z.1+2*z.2.2.1.length+freshSum K k (wireJobs z K)
def wireRowList (z : OccWire) (K k : ℕ) := wireSeeds z++forwardRows K k (initialBoundary z K k) (wireJobs z K)
def forgetPair (p : Fin n × Fin n) : EdgeLabel := (p.1.val,p.2.val)
end HYM072.OccurrenceTiles
