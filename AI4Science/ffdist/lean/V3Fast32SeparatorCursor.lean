/- Native-word cursor replay for bounded one-byte separator streams. -/
import V3Fast32SeparatorUnroll
import V3Fast32SlackCursor

namespace CDCert.V3.Fast32

theorem separator_cursor_bounds (data : ByteArray) (left pos : UInt32)
    (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size) (hl : left ≠ 0) :
    (pos - 1).toNat < data.size ∧
      (left - 1).toNat ≤ (pos - 1).toNat ∧ (pos - 1).toNat ≤ data.size := by
  have hr := cursor_rem left hl
  have hpz : pos ≠ 0 := by
    intro hz
    rw [hz] at hlp
    change left.toNat ≤ 0 at hlp
    omega
  have hpr := cursor_rem pos hpz
  omega

def separatorScan2Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 : Vec UInt32 m) (D0 D1 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 : UInt32) (par : Bool) : Bool :=
  if hl : left = 0 then par && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  else
    have hb := separator_cursor_bounds data left pos hlp hp hl
    let d := (data[(pos - 1).toNat]'hb.1).toNat
    if hd : d < m then
      separatorScan2Cursor s data r0 r1 D0 D1
        (left - 1) (pos - 1) hb.2.1 hb.2.2 (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (xor par (oddAt s d))
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

@[inline] def separator2Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) : Bool :=
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  let d1 := Native.idAt data 1 packedBase 1
  if h1 : d1 < m then
    let d0 := Native.idAt data 1 packedBase 0
    if h0 : d0 < m then
      let r0 := P.maskRow.get d0 h0
      let r1 := P.maskRow.get d1 h1
      let D0 := s.loc.get d0 h0
      let D1 := s.loc.get d1 h1
      separatorScan2Cursor s data r0 r1 D0 D1
        separatorCount.toUInt32 (separatorBase + separatorCount).toUInt32
        (by rw [hl, he]; omega) (by rw [he]; exact hb) 0 0 false
    else false
  else false

def separatorScan3Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 : Vec UInt32 m) (D0 D1 D2 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 : UInt32) (par : Bool) : Bool :=
  if hl : left = 0 then par && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  else
    have hb := separator_cursor_bounds data left pos hlp hp hl
    let d := (data[(pos - 1).toNat]'hb.1).toNat
    if hd : d < m then
      separatorScan3Cursor s data r0 r1 r2 D0 D1 D2
        (left - 1) (pos - 1) hb.2.1 hb.2.2 (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (xor par (oddAt s d))
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

@[inline] def separator3Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) : Bool :=
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  let d2 := Native.idAt data 1 packedBase 2
  if h2 : d2 < m then
    let d1 := Native.idAt data 1 packedBase 1
    if h1 : d1 < m then
      let d0 := Native.idAt data 1 packedBase 0
      if h0 : d0 < m then
        let r0 := P.maskRow.get d0 h0
        let r1 := P.maskRow.get d1 h1
        let r2 := P.maskRow.get d2 h2
        let D0 := s.loc.get d0 h0
        let D1 := s.loc.get d1 h1
        let D2 := s.loc.get d2 h2
        separatorScan3Cursor s data r0 r1 r2 D0 D1 D2
          separatorCount.toUInt32 (separatorBase + separatorCount).toUInt32
          (by rw [hl, he]; omega) (by rw [he]; exact hb) 0 0 0 false
      else false
    else false
  else false

def separatorScan4Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 : Vec UInt32 m) (D0 D1 D2 D3 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 a3 : UInt32) (par : Bool) : Bool :=
  if hl : left = 0 then par && ((a3 &&& D3) == 0) && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  else
    have hb := separator_cursor_bounds data left pos hlp hp hl
    let d := (data[(pos - 1).toNat]'hb.1).toNat
    if hd : d < m then
      separatorScan4Cursor s data r0 r1 r2 r3 D0 D1 D2 D3
        (left - 1) (pos - 1) hb.2.1 hb.2.2 (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (a3 ^^^ r3.get d hd) (xor par (oddAt s d))
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

@[inline] def separator4Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) : Bool :=
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  let d3 := Native.idAt data 1 packedBase 3
  if h3 : d3 < m then
    let d2 := Native.idAt data 1 packedBase 2
    if h2 : d2 < m then
      let d1 := Native.idAt data 1 packedBase 1
      if h1 : d1 < m then
        let d0 := Native.idAt data 1 packedBase 0
        if h0 : d0 < m then
          let r0 := P.maskRow.get d0 h0
          let r1 := P.maskRow.get d1 h1
          let r2 := P.maskRow.get d2 h2
          let r3 := P.maskRow.get d3 h3
          let D0 := s.loc.get d0 h0
          let D1 := s.loc.get d1 h1
          let D2 := s.loc.get d2 h2
          let D3 := s.loc.get d3 h3
          separatorScan4Cursor s data r0 r1 r2 r3 D0 D1 D2 D3
            separatorCount.toUInt32 (separatorBase + separatorCount).toUInt32
            (by rw [hl, he]; omega) (by rw [he]; exact hb) 0 0 0 0 false
        else false
      else false
    else false
  else false

def separatorScan5Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (D0 D1 D2 D3 D4 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 a3 a4 : UInt32) (par : Bool) : Bool :=
  if hl : left = 0 then par && ((a4 &&& D4) == 0) && ((a3 &&& D3) == 0) && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  else
    have hb := separator_cursor_bounds data left pos hlp hp hl
    let d := (data[(pos - 1).toNat]'hb.1).toNat
    if hd : d < m then
      separatorScan5Cursor s data r0 r1 r2 r3 r4 D0 D1 D2 D3 D4
        (left - 1) (pos - 1) hb.2.1 hb.2.2 (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (a3 ^^^ r3.get d hd) (a4 ^^^ r4.get d hd) (xor par (oddAt s d))
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

@[inline] def separator5Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) : Bool :=
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  let d4 := Native.idAt data 1 packedBase 4
  if h4 : d4 < m then
    let d3 := Native.idAt data 1 packedBase 3
    if h3 : d3 < m then
      let d2 := Native.idAt data 1 packedBase 2
      if h2 : d2 < m then
        let d1 := Native.idAt data 1 packedBase 1
        if h1 : d1 < m then
          let d0 := Native.idAt data 1 packedBase 0
          if h0 : d0 < m then
            let r0 := P.maskRow.get d0 h0
            let r1 := P.maskRow.get d1 h1
            let r2 := P.maskRow.get d2 h2
            let r3 := P.maskRow.get d3 h3
            let r4 := P.maskRow.get d4 h4
            let D0 := s.loc.get d0 h0
            let D1 := s.loc.get d1 h1
            let D2 := s.loc.get d2 h2
            let D3 := s.loc.get d3 h3
            let D4 := s.loc.get d4 h4
            separatorScan5Cursor s data r0 r1 r2 r3 r4 D0 D1 D2 D3 D4
              separatorCount.toUInt32 (separatorBase + separatorCount).toUInt32
              (by rw [hl, he]; omega) (by rw [he]; exact hb) 0 0 0 0 0 false
          else false
        else false
      else false
    else false
  else false

/-- One guard establishes all separator-byte bounds. Unbounded or wider input
 uses the already proved general separator kernel. -/
@[inline] def separatorCursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat) : Bool :=
  if width = 1 then
    if hb : separatorBase + separatorCount ≤ data.size ∧ data.size < 2 ^ 31 then
      match count with
      | 2 => separator2Cursor P s data packedBase separatorBase separatorCount hb.1 hb.2
      | 3 => separator3Cursor P s data packedBase separatorBase separatorCount hb.1 hb.2
      | 4 => separator4Cursor P s data packedBase separatorBase separatorCount hb.1 hb.2
      | 5 => separator5Cursor P s data packedBase separatorBase separatorCount hb.1 hb.2
      | _ => separatorFast P s data width packedBase separatorBase separatorCount count
    else separatorFast P s data width packedBase separatorBase separatorCount count
  else separatorFast P s data width packedBase separatorBase separatorCount count

end CDCert.V3.Fast32
