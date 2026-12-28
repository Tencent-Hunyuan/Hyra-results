/- Option A core (Mathlib-free, total): the fast chunk checker of the speed sprint (in-place state, flat
representation, odd counter, node counting), made total with fuel. Its soundness statements are frozen in
CDCert/FastSpec.lean and must be proved verbatim (no proof here). -/
import CDCert.Core

namespace CDCert
namespace Fast

/-- Flat matrix representation: detector lists, logical masks, incident-column lists per detector. -/
structure Mx where
  m : Nat
  k : Nat
  n : Nat
  supp : Array (List Nat)
  lab : Array Nat
  touch : Array (List Nat)

/-- Logical mask of a list of row indices. -/
def maskOf : List Nat → Nat
  | [] => 0
  | j :: js => (1 <<< j) ||| maskOf js

/-- Incidence lists: column c is appended to every detector of column c, for c = 0 .. n-1 (increasing order). -/
def addCol (c : Nat) : List Nat → Array (List Nat) → Array (List Nat)
  | [], t => t
  | d :: ds, t => addCol c ds (t.modify d (· ++ [c]))

def buildTouch (supp : Array (List Nat)) : Nat → Array (List Nat) → Array (List Nat)
  | 0, t => t
  | i + 1, t => let c := supp.size - (i + 1); buildTouch supp i (addCol c (supp.getD c []) t)

/-- The representation the executable uses for a parsed column list. -/
def ofCols (C : Cols) : Mx :=
  ⟨C.m, C.k, C.n, C.supp, C.lab.map maskOf, buildTouch C.supp C.supp.size (Array.replicate C.m [])⟩

structure St where
  avail : ByteArray
  synd : ByteArray
  seen : ByteArray
  odd : Nat
  logm : Nat
  pos : Nat
  nodes : Nat

def flipDets : List Nat → ByteArray → Nat → ByteArray × Nat
  | [], s, o => (s, o)
  | d :: ds, s, o =>
    let v := s.get! d
    flipDets ds (s.set! d (1 - v)) (if v == 0 then o + 1 else o - 1)

/-- Select / deselect column c (toggle its detectors, update the odd counter and the logical mask). -/
def flip (M : Mx) (c : Nat) (st : St) : St :=
  match st with
  | ⟨avail, synd, seen, odd, logm, pos, nodes⟩ =>
    let (synd, odd) := flipDets (M.supp.getD c []) synd odd
    ⟨avail, synd, seen, odd, logm ^^^ M.lab.getD c 0, pos, nodes⟩

def setAvail (c : Nat) (v : UInt8) (st : St) : St :=
  match st with
  | ⟨avail, synd, seen, odd, logm, pos, nodes⟩ => ⟨avail.set! c v, synd, seen, odd, logm, pos, nodes⟩

def restoreAvail : List Nat → St → St
  | [], st => st
  | c :: cs, st => restoreAvail cs (setAvail c 1 st)

/-- Mark the available columns of a list in `seen`; `none` if a column is already marked. -/
def markAvail (avail : ByteArray) : List Nat → ByteArray → Option ByteArray
  | [], s => some s
  | c :: cs, s =>
    if avail.get! c == 1 then
      if s.get! c == 1 then none else markAvail avail cs (s.set! c 1)
    else markAvail avail cs s

def unmark : List Nat → ByteArray → ByteArray
  | [], s => s
  | c :: cs, s => unmark cs (s.set! c 0)

/-- Mark the available neighbours of every packing detector (no intermediate list; equal to
`markAvail avail (ds.flatMap touch)`). -/
def markDs (M : Mx) (avail : ByteArray) : List Nat → ByteArray → Option ByteArray
  | [], s => some s
  | d :: ds, s => match markAvail avail (M.touch.getD d []) s with
    | none => none
    | some s => markDs M avail ds s

def unmarkDs (M : Mx) : List Nat → ByteArray → ByteArray
  | [], s => s
  | d :: ds, s => unmarkDs M ds (unmark (M.touch.getD d []) s)

/-- Packing disjointness via the scratch array; returns the restored scratch on success. -/
def packOK (M : Mx) (ds : List Nat) (st : St) : Option St :=
  match st with
  | ⟨avail, synd, seen, odd, logm, pos, nodes⟩ =>
    match markDs M avail ds seen with
    | none => none
    | some s => some ⟨avail, synd, unmarkDs M ds s, odd, logm, pos, nodes⟩

def setPos (p : Nat) (st : St) : St :=
  match st with
  | ⟨avail, synd, seen, odd, logm, _, nodes⟩ => ⟨avail, synd, seen, odd, logm, p, nodes⟩

def bump (st : St) : St :=
  match st with
  | ⟨avail, synd, seen, odd, logm, pos, nodes⟩ => ⟨avail, synd, seen, odd, logm, pos, nodes + 1⟩

section
variable (M : Mx) (cl : Bool) (W : Nat) (data : ByteArray)

mutual
def node (fuel : Nat) (w : Nat) (st0 : St) : Option St :=
  let st := bump st0
  let nonzero := decide (st.odd > 0)
  if !(decide (1 ≤ w) && decide (w ≤ W) && (if cl then nonzero else (nonzero || st.logm == 0))) then none else
  match readU8 data st.pos with
  | none => none
  | some (op, p1) =>
    if op = 67 then (if !cl && !nonzero && st.logm == 0 then some (setPos p1 st) else none)
    else if op = 87 then (if nonzero && decide (w = W) then some (setPos p1 st) else none)
    else if op = 68 then
      match readU16 data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some (setPos p2 st) else none
    else if op = 80 then
      match readU8 data p1 with
      | none => none
      | some (cnt, p2) => match readU16s data cnt p2 with
        | none => none
        | some (ds, p3) =>
          if decide (W - w < ds.length) && decide ds.Nodup && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
          then packOK M ds (setPos p3 st) else none
    else if op = 66 then
      match readU16 data p1 with
      | none => none
      | some (d, p2) =>
        let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
        if nonzero && decide (w < W) && decide (d < M.m) && st.synd.get! d == 1 && !choices.isEmpty then
          match fuel with
          | 0 => none
          | f + 1 => match kids f w choices (setPos p2 st) with
            | none => none
            | some st' => some (restoreAvail choices st')
        else none
    else none
termination_by (fuel, 0)

def kids (fuel : Nat) (w : Nat) : List Nat → St → Option St
  | [], st => some st
  | c :: cs, st =>
    match node fuel (w + 1) (flip M c (setAvail c 0 st)) with
    | none => none
    | some st' => kids fuel w cs (flip M c st')
termination_by l => (fuel, l.length + 1)
end

/-- Root chunk: avail = {c ≠ r : key r ≤ key c}, r selected, records from position 63. -/
def chunk (keys : Array Nat) (r : Nat) : Option St :=
  let avail := ByteArray.mk (Array.ofFn (fun c : Fin M.n =>
    if c.val ≠ r && keys.getD r 0 ≤ keys.getD c.val 0 then (1 : UInt8) else 0))
  node M cl W data W 1 (flip M r ⟨avail, ByteArray.mk (Array.replicate M.m 0), ByteArray.mk (Array.replicate M.n 0), 0, 0, 63, 0⟩)
end

end Fast
end CDCert
