import V3Fast32Setup
import V3NativeState

namespace CDCert.V3.Fast32
open CDCert.Fast

abbrev State := TwoLevel.ExecP6.StP6
abbrev chosenToList := TwoLevel.ExecP6.chosenToList

@[inline] def fail {m : Nat} (s : State m) : State m := { s with ok := false }
@[inline] def setPos {m : Nat} (pos : UInt32) (s : State m) : State m := { s with pos := pos }

/-- A checked increment makes counter wraparound an explicit failure. -/
@[inline] def bump {m : Nat} (s : State m) : State m :=
  if s.nodes == 0xFFFFFFFFFFFFFFFF then fail s else { s with nodes := s.nodes + 1 }

def initState (M : Mx) (N : Native.Pre) (snap : TwoLevel.Exec.Snap) (cap : Nat) : State M.m :=
  let (s0, s1, s2) := TwoLevel.ExecP6.initSynd3 M.m snap.synd
  ⟨Vec.ofFn (fun d => (Native.localMask snap.avail (N.touch.getD d.val #[]).toList).toUInt32),
    TwoLevel.ExecP6.initChosenBuf cap snap.chosen,
    Vec.ofFn (fun d => d), Vec.replicate M.m 0,
    s0, s1, s2, snap.logm.toUInt64, 0, 0, true⟩

def clearCSR {m n : Nat} (P : Pre m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen)
    (loc : Vec UInt32 m) : Vec UInt32 m :=
  if h : idx < stop then
    let hi := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    clearCSR P (idx + 1) stop hstop (loc.set d.val (loc.get d.val d.isLt &&& (~~~bit)) d.isLt)
  else loc
termination_by stop - idx

def restoreCSR {m n : Nat} (P : Pre m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen)
    (loc : Vec UInt32 m) : Vec UInt32 m :=
  if h : idx < stop then
    let hi := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    restoreCSR P (idx + 1) stop hstop (loc.set d.val (loc.get d.val d.isLt ||| bit) d.isLt)
  else loc
termination_by stop - idx

def select {m n : Nat} (P : Pre m n) (w : Nat) (c : Fin n) (s : State m) : State m :=
  let info := P.colInfo.get c.val c.isLt
  match s with
  | ⟨loc, chosen, ds, dom, s0, s1, s2, logm, nodes, pos, ok⟩ =>
    ⟨clearCSR P info.start info.stop (P.hcolStop c) loc,
      chosen.set! w c.val.toUInt32, ds, dom,
      s0 ^^^ info.s0, s1 ^^^ info.s1, s2 ^^^ info.s2, logm ^^^ info.lab,
      nodes, pos, ok⟩

@[inline] def deselect {m n : Nat} (P : Pre m n) (c : Fin n) (s : State m) : State m :=
  let info := P.colInfo.get c.val c.isLt
  match s with
  | ⟨loc, chosen, ds, dom, s0, s1, s2, logm, nodes, pos, ok⟩ =>
    ⟨loc, chosen, ds, dom,
      s0 ^^^ info.s0, s1 ^^^ info.s1, s2 ^^^ info.s2, logm ^^^ info.lab,
      nodes, pos, ok⟩

def restoreOne {m n : Nat} (P : Pre m n) (c : Fin n) (s : State m) : State m :=
  let info := P.colInfo.get c.val c.isLt
  { s with loc := restoreCSR P info.start info.stop (P.hcolStop c) s.loc }

def restoreMaskLoc {m n : Nat} (P : Pre m n) (row : Array (Fin n))
    (mask : UInt32) (k : Nat) (loc : Vec UInt32 m) : Vec UInt32 m :=
  if hk : k < row.size then
    if mask == 0 then loc
    else
      let loc := if (mask &&& 1) != 0 then
          let c := row[k]
          let info := P.colInfo.get c.val c.isLt
          restoreCSR P info.start info.stop (P.hcolStop c) loc
        else loc
      restoreMaskLoc P row (mask >>> 1) (k + 1) loc
  else loc
termination_by row.size - k

def restoreMask {m n : Nat} (P : Pre m n) (row : Array (Fin n))
    (mask : UInt32) (k : Nat) (s : State m) : State m :=
  { s with loc := restoreMaskLoc P row mask k s.loc }

end CDCert.V3.Fast32
