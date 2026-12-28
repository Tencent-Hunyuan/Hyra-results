/-
TwoLevel/ExecFastSpec.lean — statement for the fast L1 task check, v1 . Paired with
TwoLevel/ExecFastCore.lean before any proof. Statement only; nothing is proved here.

Why this suffices: the frozen ExecSpec v2 X6 / X7 / X8 take, as a hypothesis, that every task cut of every root has
`∃ data, Exec.task1 (ofCols E) W (gArr G) list data s fuel = true`. `Stmt_fastTask` gives exactly that from an accepted
fast task with the same bytes, snapshot, W, symmetry arrays, list and fuel, so the proved X6–X8 and their proofs are
used unchanged. The glue must pass `pre := mkPre (ofCols E)`; `incOf` is not an argument of the fast task (it is used
only inside `mkPre`).
-/
import TwoLevel.ExecFastCore
import CDCert.Core

namespace CDCert
namespace TwoLevel
open Exec Fast

/-- **XF (fast task refinement).** For a well-formed E′ (`Cols.WF`: support lists duplicate-free and in range), an
accepted fast task is an accepted frozen task. -/
def Stmt_fastTask : Prop :=
  ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (s : Snap) (fuel : Nat),
    E.WF →
    ExecF.task1 (ExecF.mkPre (ofCols E)) (ofCols E) W G list data s fuel = true →
    Exec.task1 (ofCols E) W G list data s fuel = true

end TwoLevel
end CDCert
