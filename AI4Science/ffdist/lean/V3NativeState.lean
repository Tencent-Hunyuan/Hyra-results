import V3NativeSetup
import TwoLevel.ExecCore

namespace CDCert.V3.Native
open CDCert.Fast

/-- Exact native state. Local domains use Nat bits; no represented bit is truncated. -/
structure State where
  avail : ByteArray
  synd : ByteArray
  loc : Array Nat
  odd : Nat
  logm : Nat
  chosen : List Nat
  pos : Nat
  nodes : Nat
  ok : Bool

/-- Bit i represents the i-th column of this detector's canonical touch row. -/
def localMask (avail : ByteArray) : List Nat → Nat
  | [] => 0
  | c :: cs => (if avail.get! c == 1 then 1 else 0) ||| (localMask avail cs <<< 1)

def initLoc (P : Pre) (avail : ByteArray) : Array Nat :=
  P.touch.map fun row => localMask avail row.toList

/-- Clear exactly one bit without a bounded-word complement. -/
@[inline] def clearBit (mask i : Nat) : Nat :=
  mask ^^^ (mask &&& (1 <<< i))

/-- Apply sparse detector/local-index incidences. Repeated entries are harmless. -/
def updateLoc (value : Bool) : List (Nat × Nat) → Array Nat → Array Nat
  | [], loc => loc
  | (d, i) :: rest, loc =>
    let old := loc.getD d 0
    let new := if value then old ||| (1 <<< i) else clearBit old i
    updateLoc value rest (loc.set! d new)

/-- Same sparse update with setup-cached one-hots. No shift occurs in this loop. -/
def updateLocCached (value : Bool) : List (Nat × Nat) → Array Nat → Array Nat
  | [], loc => loc
  | (d, bit) :: rest, loc =>
    let old := loc.getD d 0
    let new := if value then old ||| bit else old ^^^ (old &&& bit)
    updateLocCached value rest (loc.set! d new)

def initState (_M : Mx) (P : Pre) (snap : TwoLevel.Exec.Snap) : State :=
  ⟨snap.avail, snap.synd, initLoc P snap.avail, snap.odd, snap.logm, snap.chosen, 0, 0, true⟩

@[inline] def setPos (pos : Nat) (s : State) : State := { s with pos := pos }
@[inline] def bump (s : State) : State := { s with nodes := s.nodes + 1 }
@[inline] def fail (s : State) : State := { s with ok := false }

def disable (P : Pre) (c : Nat) (s : State) : State :=
  { s with
    avail := s.avail.set! c 0
    loc := updateLocCached false (P.cachedBits.getD c []) s.loc }

def toggle (M : Mx) (c : Nat) (s : State) : State :=
  let (synd, odd) := Fast.flipDets (M.supp.getD c []) s.synd s.odd
  { s with synd := synd, odd := odd, logm := s.logm ^^^ M.lab.getD c 0 }

/-- Select a currently available column, preserving cumulative sibling exclusion. -/
def select (M : Mx) (P : Pre) (c : Nat) (s : State) : State :=
  let t := toggle M c (disable P c s)
  { t with chosen := c :: t.chosen }

/-- Undo the selected column's parity effect; availability remains excluded. -/
def deselect (M : Mx) (c : Nat) (s : State) : State :=
  let t := toggle M c s
  { t with chosen := t.chosen.tail }

def restoreOne (P : Pre) (c : Nat) (s : State) : State :=
  { s with
    avail := s.avail.set! c 1
    loc := updateLocCached true (P.cachedBits.getD c []) s.loc }

/-- Restore exactly the parent's initially eligible children. -/
def restore (P : Pre) : List Nat → State → State
  | [], s => s
  | c :: cs, s => restore P cs (restoreOne P c s)

/-- Restore from the saved parent mask without constructing a child list. -/
def restoreMask (P : Pre) (row : Array Nat) (mask : Nat) (k : Nat) (s : State) : State :=
  if hk : k < row.size then
    let s := if mask.testBit k then restoreOne P row[k] s else s
    restoreMask P row mask (k + 1) s
  else s
termination_by row.size - k

end CDCert.V3.Native
