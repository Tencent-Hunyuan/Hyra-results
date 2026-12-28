/- Executable core: a chunk checker on a column-list representation. This module imports nothing
beyond Lean core (no Mathlib), so the `ffdist-direct` executable is compiled from these definitions.
Its soundness against the frozen semantics is proved in CDCert/CheckSound.lean (`Cols.checkChunk_sound`). -/

namespace CDCert

/-- Decoded proof tree (the same shape as `Trace` in Spec.lean; converted by `CTrace.toTrace`). -/
inductive CTrace where
  | branch (d : Nat) (kids : List CTrace)
  | closed
  | budget
  | dead (d : Nat)
  | pack (ds : List Nat)

/-- Column-list representation of a matrix file: detector list and logical-row list of each column. -/
structure Cols where
  m : Nat
  k : Nat
  n : Nat
  supp : Array (List Nat)
  lab : Array (List Nat)

namespace Cols

variable (C : Cols)

/-- Well-formedness (prod_check.cpp rejects duplicate or out-of-range detectors when it reads the matrix). -/
def WF : Prop :=
  C.supp.size = C.n ∧ C.lab.size = C.n ∧
  (∀ c < C.n, (C.supp.getD c []).Nodup ∧ ∀ d ∈ C.supp.getD c [], d < C.m) ∧
  (∀ c < C.n, (C.lab.getD c []).Nodup ∧ ∀ j ∈ C.lab.getD c [], j < C.k)

instance : Decidable C.WF := by unfold WF; infer_instance

/-- Incident columns of every detector, in increasing column order (computed from the definition). -/
def touch : Array (List (Fin C.n)) :=
  Array.ofFn (fun d : Fin C.m => (List.finRange C.n).filter (fun c => decide (d.val ∈ C.supp.getD c.val [])))

end Cols

/-! ### State: copying boolean arrays -/

/-- Flip the listed entries. -/
def toggle (a : Array Bool) (l : List Nat) : Array Bool := l.foldl (fun a d => a.modify d not) a

/-- Available neighbours of detector `d` (implementation of `Mat.nbrs`). -/
def nbrsI (C : Cols) (touch : Array (List (Fin C.n))) (avail : Array Bool) (d : Nat) : List (Fin C.n) :=
  (touch.getD d []).filter (fun c => avail.getD c.val false)

/-! ### Byte reading (untrusted: soundness never depends on how bytes are decoded) -/

def readU8 (data : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if pos < data.size then some ((data.get! pos).toNat, pos + 1) else none

def readU16 (data : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if pos + 1 < data.size then some ((data.get! pos).toNat + 256 * (data.get! (pos + 1)).toNat, pos + 2) else none

def readU16s (data : ByteArray) : Nat → Nat → Option (List Nat × Nat)
  | 0, pos => some ([], pos)
  | k + 1, pos => match readU16 data pos with
    | none => none
    | some (d, p) => match readU16s data k p with
      | none => none
      | some (ds, p') => some (d :: ds, p')

/-! ### The checker -/

section Checker
variable (C : Cols) (touch : Array (List (Fin C.n))) (cl : Bool) (W : Nat) (data : ByteArray)

def preB (synd logm : Array Bool) (w : Nat) : Bool :=
  decide (1 ≤ w) && decide (w ≤ W) && (if cl then synd.any id else (synd.any id || !logm.any id))

/-- Duplicate-free test for a list of columns with a marking array (O(length)). -/
def nodupFinGo {n : Nat} : List (Fin n) → Array Bool → Bool
  | [], _ => true
  | c :: cs, seen => !(seen.getD c.val false) && nodupFinGo cs (seen.setIfInBounds c.val true)

def nodupFin {n : Nat} (l : List (Fin n)) : Bool := nodupFinGo l (Array.replicate n false)

/-- Packing leaf test: count > W - w, distinct odd detectors, pairwise disjoint available neighbourhoods
(checked as: the concatenation of the neighbourhood lists has no repeated column). -/
def packB (avail synd : Array Bool) (w : Nat) (ds : List Nat) : Bool :=
  decide (W - w < ds.length) && decide ds.Nodup && ds.all (fun d => decide (d < C.m) && synd.getD d false) &&
    nodupFin (ds.flatMap (nbrsI C touch avail))

mutual
/-- Check one node record stream at state (avail, synd, logm, w); return the decoded tree. -/
def checkNode (fuel : Nat) (avail synd logm : Array Bool) (w pos : Nat) : Option (CTrace × Nat) :=
  if preB cl W synd logm w = false then none else
  match readU8 data pos with
  | none => none
  | some (op, p1) =>
    if op = 67 then        -- 'C'
      if !cl && !synd.any id && !logm.any id then some (.closed, p1) else none
    else if op = 87 then   -- 'W'
      if synd.any id && decide (w = W) then some (.budget, p1) else none
    else if op = 68 then   -- 'D'
      match readU16 data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < C.m) && synd.getD d false && (nbrsI C touch avail d).isEmpty then some (.dead d, p2) else none
    else if op = 80 then   -- 'P'
      match readU8 data p1 with
      | none => none
      | some (cnt, p2) => match readU16s data cnt p2 with
        | none => none
        | some (ds, p3) => if packB C touch W avail synd w ds then some (.pack ds, p3) else none
    else if op = 66 then   -- 'B'
      match readU16 data p1 with
      | none => none
      | some (d, p2) =>
        if synd.any id && decide (w < W) && decide (d < C.m) && synd.getD d false &&
            !(nbrsI C touch avail d).isEmpty then
          match fuel with
          | 0 => none
          | f + 1 => match checkKids f avail synd logm w (nbrsI C touch avail d) p2 with
            | none => none
            | some (ts, p3) => some (.branch d ts, p3)
        else none
    else none
termination_by (fuel, 0)

/-- Children of a branch, in order; child `c` selects `c`, and `c` stays unavailable for later siblings. -/
def checkKids (fuel : Nat) (avail synd logm : Array Bool) (w : Nat) : List (Fin C.n) → Nat → Option (List CTrace × Nat)
  | [], pos => some ([], pos)
  | c :: cs, pos =>
    let avail' := avail.setIfInBounds c.val false
    match checkNode fuel avail' (toggle synd (C.supp.getD c.val [])) (toggle logm (C.lab.getD c.val [])) (w + 1) pos with
    | none => none
    | some (t, p) => match checkKids fuel avail' synd logm w cs p with
      | none => none
      | some (ts, p') => some (t :: ts, p')
termination_by l => (fuel, l.length + 1)
end

/-- Check a root chunk's record stream from `pos` (after the header): returns the tree and the end position. -/
def checkChunk (keys : Array Nat) (r : Fin C.n) (pos : Nat) : Option (CTrace × Nat) :=
  let avail := Array.ofFn (fun c : Fin C.n => decide (c ≠ r ∧ keys.getD r.val 0 ≤ keys.getD c.val 0))
  checkNode C touch cl W data W avail
    (toggle (Array.replicate C.m false) (C.supp.getD r.val []))
    (toggle (Array.replicate C.k false) (C.lab.getD r.val [])) 1 pos

end Checker

end CDCert
