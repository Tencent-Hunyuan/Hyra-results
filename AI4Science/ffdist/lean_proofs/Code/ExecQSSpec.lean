/-
Code/ExecQSSpec.lean — statements of the STREAMING task checker .
Statements only (no proofs here). They are about the frozen v2-b definitions (TwoLevel/ExecCore.lean 8311e8b3 decoders,
Code/ExecQQ.lean 5df87d40 `task1qq`) and the new machine Code/ExecQS.lean.

* QS0 (decoder locality; to be proved by in its own file): each frozen decoder's result depends only on the bytes
 it consumed, read anywhere: the same bytes at another position of another array give the same value, shifted.
* QS1 (`Stmt_streamTaskQ`; ): if the streaming machine accepts a task after `consumed` bytes, for ANY chunking of
 the byte stream, then the frozen `task1qq` accepts exactly the first `consumed` bytes of the concatenated chunks.

Why QS1 is enough: the frozen composition (Code/ExecSpecQ.lean, Q9Q / Q10Q) needs, per verified cut, SOME byte array
`data` with `task1qq … data … cut … = true`. QS1 provides it (data = the bytes the machine consumed for that task).
The glue's pairing of tasks with cuts and the TL1S framing are reviewed glue, exactly as the TL1B framing was.
-/
import Code.ExecQS

namespace CDCert
namespace Code
namespace Exec
open CDCert.TwoLevel.Exec CDCert.Fast

/-! ### QS0: decoder locality -/

/-- `d2` holds, from position `p2` on, the `q1 - p1` bytes that `d1` holds from position `p1` on. -/
def SameBytes (d1 : ByteArray) (p1 q1 : Nat) (d2 : ByteArray) (p2 : Nat) : Prop :=
  ∀ j, j < q1 - p1 → p1 + j < d1.size ∧ p2 + j < d2.size ∧ d2.get! (p2 + j) = d1.get! (p1 + j)

/-- QS0a: `rdv` reads exactly the bytes [p1, q1) of its array (at least one), and only their values matter. -/
def Stmt_rdvLocal : Prop :=
  ∀ (d1 : ByteArray) (p1 v q1 : Nat), rdv d1 p1 = some (v, q1) →
    p1 < q1 ∧ q1 ≤ d1.size ∧
    ∀ (d2 : ByteArray) (p2 : Nat), SameBytes d1 p1 q1 d2 p2 → rdv d2 p2 = some (v, p2 + (q1 - p1))

/-- QS0b: the same for `rdList` (a count and that many varints). -/
def Stmt_rdListLocal : Prop :=
  ∀ (d1 : ByteArray) (p1 : Nat) (v : List Nat) (q1 : Nat), rdList d1 p1 = some (v, q1) →
    p1 < q1 ∧ q1 ≤ d1.size ∧
    ∀ (d2 : ByteArray) (p2 : Nat), SameBytes d1 p1 q1 d2 p2 → rdList d2 p2 = some (v, p2 + (q1 - p1))

/-- QS0c: the same for `rdPairs` (k pairs of varints; k = 0 reads nothing, hence the hypothesis p1 ≤ d1.size). -/
def Stmt_rdPairsLocal : Prop :=
  ∀ (d1 : ByteArray) (k p1 : Nat) (v : List (Nat × Nat)) (q1 : Nat), p1 ≤ d1.size → rdPairs d1 k p1 = some (v, q1) →
    p1 ≤ q1 ∧ q1 ≤ d1.size ∧
    ∀ (d2 : ByteArray) (p2 : Nat), SameBytes d1 p1 q1 d2 p2 → rdPairs d2 k p2 = some (v, p2 + (q1 - p1))

/-! ### QS1: the streamed task refines the frozen task check -/

/-- The concatenation of the chunks, in order. -/
def concatB (cs : List ByteArray) : ByteArray := cs.foldl (· ++ ·) ByteArray.empty

/-- QS1. For every matrix, W, group table, list, group arrays, cut snapshot, fuel and chunking `cs`: if the streaming
machine (with the frozen `incOf M` / `mkQPre M` and `cutsOK = false`, as in `task1qq`) accepts the task, then the
frozen `task1qq` accepts the first `consumed` bytes of the concatenated chunks. -/
def Stmt_streamTaskQ : Prop :=
  ∀ (M : Mx) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (grp : Array Nat)
    (mem : Array (List Nat)) (s : Snap) (fuel : Nat) (cs : List ByteArray),
    let c := taskStreamQ M (incOf M) W G list false grp mem (mkQPre M) s fuel cs
    c.status = .accepted →
    task1qq M W G list ((concatB cs).extract 0 c.consumed) grp mem s fuel = true

end Exec
end Code
end CDCert
