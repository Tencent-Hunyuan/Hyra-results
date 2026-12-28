/- Bridge from the executable core (CDCert/Core.lean, Mathlib-free) to the frozen semantics. -/
import CDCert.Core
import CDCert.Spec
import CDCert.Basic

open Matrix

namespace CDCert

namespace Cols
variable (C : Cols)

/-- The meaning of a column list: `H d c = 1` iff `d` is listed for column `c` (likewise `L`). -/
def toMat : Mat where
  m := C.m
  k := C.k
  n := C.n
  H := fun d c => if d.val ∈ C.supp.getD c.val [] then 1 else 0
  L := fun j c => if j.val ∈ C.lab.getD c.val [] then 1 else 0

end Cols

def availSet {n : ℕ} (avail : Array Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun c => avail.getD c.val false = true)

mutual
/-- Conversion of the executable's tree type to the frozen `Trace`. -/
def CTrace.toTrace : CTrace → Trace
  | .branch d kids => .branch d (CTrace.toTraceList kids)
  | .closed => .closed
  | .budget => .budget
  | .dead d => .dead d
  | .pack ds => .pack ds
def CTrace.toTraceList : List CTrace → List Trace
  | [] => []
  | t :: ts => t.toTrace :: CTrace.toTraceList ts
end

end CDCert
