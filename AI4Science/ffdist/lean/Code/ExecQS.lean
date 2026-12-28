/-
Code/ExecQS.lean — STREAMING task checker for Code v2-b .

A resumable pure machine that runs the frozen `node1qq` / `kids1qq` search of Code/ExecQQ.lean (5df87d40, frozen,
unchanged) with
 * the mutual recursion replaced by an explicit continuation stack (`KFrame`), the same fuel discipline, and
 * the byte array replaced by a WINDOW `buf` that holds only the bytes not yet dropped; `St1.pos` is relative to it.
`feedS` appends a chunk, runs until the next record is not yet complete in the window (or the task ends, or a check
fails), then drops the consumed bytes. Every record is decoded and checked by the frozen functions, verbatim:
rdv / rdList / rdPairs, pack1, wipeX, quotXh, imageSorted, hideCols, sel1, desel1, restore1, bump1, setPos1.
 * a decoder returning `none` on the window means "not complete yet": the machine suspends (it never commits a step
 from a failed decode; a decode that succeeds on the window succeeds identically on every extension, QS0);
 * a failed CHECK (or an unknown tag, or fuel 0 at a 'B') rejects the task at once;
 * when the root node returns, the task is ACCEPTED after `consumed` bytes (the rest of the window is the next frame).
Statement QS1 (Code/ExecQSSpec.lean): if the machine accepts after `consumed` bytes, the frozen `task1qq` accepts
exactly the first `consumed` bytes of the concatenated chunks.
-/
import Code.ExecQQ

namespace CDCert
namespace Code
namespace Exec
open CDCert.TwoLevel.Exec CDCert.Fast

/-- Continuation frames of the `node1qq` / `kids1qq` recursion. -/
inductive KFrame where
  /-- in `node1qq` at a 'B' record: after `kids1qq f choices st` returns st', the node returns `restore1 choices st'` -/
  | node (choices : List Nat)
  /-- in `kids1qq fuel (c :: cs)`: after the child `node1qq fuel …` returns st', continue with
 `kids1qq fuel cs (desel1 M c (restore1 others st'))` -/
  | kid (fuel : Nat) (c : Nat) (others : List Nat) (cs : List Nat)

/-- What the machine evaluates next. -/
inductive Ctl where
  | node (fuel : Nat) (st : St1)
  | kids (fuel : Nat) (cs : List Nat) (st : St1)
  | ret (st : St1)

inductive SStatus where
  | running | accepted | rejected | stuck
  deriving DecidableEq, Repr

/-- Machine configuration of one task. -/
structure SCfg where
  ctl : Ctl
  stack : List KFrame
  /-- the window: bytes of this task's record stream not yet dropped (then possibly bytes of the next frame) -/
  buf : ByteArray
  /-- bytes of this task already dropped from the front of the window -/
  dropped : Nat
  status : SStatus
  /-- on acceptance: the number of bytes of the task's record stream -/
  consumed : Nat

/-- One node evaluated on the window: the outcome of `node1qq`'s body for the record at `st.pos`. -/
inductive NStep where
  | fail
  | more
  | leaf (st : St1)
  | branch (f : Nat) (choices : List Nat) (st : St1)

section Stream
variable (M : Mx) (inc : ByteArray) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat))
  (cutsOK : Bool) (grp : Array Nat) (mem : Array (List Nat)) (P : QPre)

/-- The body of the frozen `node1qq` for one record, on the window `buf`, verbatim except: a decoder `none` or a
missing tag byte is `more` (wait for bytes); a recursive call becomes `branch` (its continuation is pushed). -/
def nodeStepS (buf : ByteArray) (fuel : Nat) (st0 : St1) : NStep :=
  let st := bump1 st0
  if st.pos < buf.size then
    let t := (buf.get! st.pos).toNat
    let p1 := st.pos + 1
    let w := st.chosen.length
    if t = 66 then -- 'B'
      match rdv buf p1 with
      | none => .more
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 then
          let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => .fail
          | f + 1 => .branch f choices (setPos1 p2 st)
        else .fail
    else if t = 69 then -- 'E'
      match rdv buf p1 with
      | none => .more
      | some (g, p2) =>
        if st.odd == 0 && st.logm != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) st.chosen) then .leaf (setPos1 p2 st) else .fail
    else if t = 90 then -- 'Z'
      if st.odd == 0 && st.logm == 0 then .leaf (setPos1 p1 st) else .fail
    else if t = 87 then -- 'W'
      if decide (st.odd > 0) && decide (W ≤ w) then .leaf (setPos1 p1 st) else .fail
    else if t = 75 then -- 'K'
      match rdv buf p1 with
      | none => .more
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then .leaf (setPos1 p2 st) else .fail
    else if t = 80 then -- 'P'
      match rdList buf p1 with
      | none => .more
      | some (ds, p2) =>
        if decide (W - w < ds.length) && decide ds.Nodup && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
        then match pack1 M ds (setPos1 p2 st) with
          | none => .fail
          | some st' => .leaf st'
        else .fail
    else if t = 83 then -- 'S'
      match rdList buf p1 with
      | none => .more
      | some (ds, p2) => match rdv buf p2 with
        | none => .more
        | some (ns, p3) => match rdPairs buf ns p3 with
          | none => .more
          | some (steps, p4) => match rdv buf p4 with
            | none => .more
            | some (td, p5) =>
              if decide (ds.length = W - w) && decide (0 < ds.length) && decide ds.Nodup &&
                  ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) && wipeX M inc st ds steps td
              then match pack1 M ds (setPos1 p5 st) with
                | none => .fail
                | some st' => .leaf st'
              else .fail
    else if t = 81 then -- 'Q'
      match rdList buf p1 with
      | none => .more
      | some (ds, p2) => match rdv buf p2 with
        | none => .more
        | some (k, p3) => match rdPairs buf k p3 with
          | none => .more
          | some (hint, p4) =>
            if decide (ds.length ≤ W - w) && decide (W - w - ds.length ≤ 2) && decide ds.Nodup &&
                ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) &&
                quotXh P M st.avail st.synd ds (W - w - ds.length) hint
            then match pack1 M ds (setPos1 p4 st) with
              | none => .fail
              | some st' => .leaf st'
            else .fail
    else if t = 88 then -- 'X' (task cut)
      if cutsOK then
        .leaf { setPos1 p1 st with cuts := ⟨st.avail, st.synd, st.odd, st.logm, st.chosen⟩ :: st.cuts }
      else .fail
    else .fail
  else .more

/-- Run at most `b` machine steps; stop at a suspension (`more`), an acceptance or a rejection. Budget exhaustion
gives `stuck` (never accepted). -/
def runS : Nat → SCfg → SCfg
  | 0, c => if c.status = .running then { c with status := .stuck } else c
  | b + 1, c =>
    if c.status ≠ .running then c else
    match c.ctl with
    | .node fuel st =>
      match nodeStepS M inc W G list cutsOK P c.buf fuel st with
      | .fail => { c with status := .rejected }
      | .more => c
      | .leaf st' => runS b { c with ctl := .ret st' }
      | .branch f ch st' => runS b { c with ctl := .kids f ch st', stack := .node ch :: c.stack }
    | .kids _ [] st => runS b { c with ctl := .ret st }
    | .kids fuel (x :: cs) st =>
      let others := (mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)
      runS b { c with ctl := .node fuel (hideCols others (sel1 M x st)), stack := .kid fuel x others cs :: c.stack }
    | .ret st =>
      match c.stack with
      | [] => { c with status := .accepted, consumed := c.dropped + st.pos }
      | .node ch :: rest => runS b { c with ctl := .ret (restore1 ch st), stack := rest }
      | .kid fuel x others cs :: rest =>
        runS b { c with ctl := .kids fuel cs (desel1 M x (restore1 others st)), stack := rest }

/-- Drop the consumed bytes in front of a suspended node. -/
def trimS (c : SCfg) : SCfg :=
  match c.status, c.ctl with
  | .running, .node fuel st =>
    { c with buf := c.buf.extract st.pos c.buf.size, ctl := .node fuel (setPos1 0 st), dropped := c.dropped + st.pos }
  | _, _ => c

/-- Step budget of one feed: each node step consumes a byte or stops, and every push or pop is paid by one. -/
def budgetS (c : SCfg) : Nat := 8 * (c.buf.size + c.stack.length + 2)

/-- Feed one chunk. A task that is no longer running ignores further chunks (the glue takes the leftover). -/
def feedS (c : SCfg) (chunk : ByteArray) : SCfg :=
  if c.status ≠ .running then c else
  let c1 := { c with buf := c.buf ++ chunk }
  trimS (runS M inc W G list cutsOK grp mem P (budgetS c1) c1)

/-- The start configuration of a task: exactly `task1qq`'s start state at the cut snapshot. -/
def initS (s : Snap) (fuel : Nat) : SCfg :=
  ⟨.node fuel ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩,
   [], ByteArray.empty, 0, .running, 0⟩

/-- The streamed task: all chunks fed in order. -/
def taskStreamQ (s : Snap) (fuel : Nat) (cs : List ByteArray) : SCfg :=
  cs.foldl (feedS M inc W G list cutsOK grp mem P) (initS M s fuel)

end Stream

/-- Glue helper (not part of any statement): the bytes after an accepted task (the start of the next frame). -/
def leftoverS (c : SCfg) : ByteArray :=
  c.buf.extract (c.consumed - c.dropped) c.buf.size

end Exec
end Code
end CDCert
