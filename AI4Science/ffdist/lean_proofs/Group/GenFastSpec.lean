/-
Group/GenFastSpec.lean — statements for the faster symmetry-witness check (paired with Group/GenFastCore.lean).
Statements only.

Why these suffice: the proved Q9g / Q10g / Q9Qg / Q10Qg (Group/GenSpec) take `genQOK … = true`; SF3 gives exactly that
from the fast `genQOKF` (same arguments), so a front end may call genQOKF and the proved chain applies unchanged.
SF1 is also usable for the explicit-list path of any future front end (it is a per-witness refinement of the frozen
`symOK`).
-/
import Group.GenFastCore
import CDCert.Core

namespace CDCert
namespace Group
open CDCert.TwoLevel.Exec CDCert.Code.Exec

/-- **SF1 (fast witness check).** For a well-formed column matrix, `symOKF` accepting implies the frozen `symOK`. -/
def Stmt_symOKF : Prop :=
  ∀ (C : Cols) (cl : Bool) (keys : Array Nat) (w : SymW), C.WF → symOKF C cl keys w = true → symOK C cl keys w = true

/-- **SF2 (fast generator certificate, two-level form).** -/
def Stmt_genOKF : Prop :=
  ∀ (E : Cols) (keys roots : Array Nat) (gens : List SymW) (words : Array (List Nat)),
    E.WF → genOKF E keys roots gens words = true → genOK E keys roots gens words = true

/-- **SF3 (fast generator certificate, code form).** -/
def Stmt_genQOKF : Prop :=
  ∀ (E : Cols) (keys roots : Array Nat) (gens : List SymW) (words : Array (List Nat)) (grp : Array Nat)
    (mem : Array (List Nat)),
    E.WF → genQOKF E keys roots gens words grp mem = true → genQOK E keys roots gens words grp mem = true

end Group
end CDCert
