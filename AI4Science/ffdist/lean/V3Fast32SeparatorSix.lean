/- Additive six-domain register separator with bounded native-word cursor. -/
import V3Fast32SeparatorCursor

namespace CDCert.V3.Fast32

/-- Each separator detector is decoded once and contributes to all six masks. -/
def separatorScan6 {m : Nat} (s : State m) (data : ByteArray) (width base : Nat)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (D0 D1 D2 D3 D4 D5 : UInt32) :
    Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Bool → Bool
  | 0, a0, a1, a2, a3, a4, a5, par => par && ((a5 &&& D5) == 0) && ((a4 &&& D4) == 0) && ((a3 &&& D3) == 0) && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  | left + 1, a0, a1, a2, a3, a4, a5, par =>
    let d := Native.idAt data width base left
    if hd : d < m then
      separatorScan6 s data width base r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 left
        (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (a3 ^^^ r3.get d hd) (a4 ^^^ r4.get d hd) (a5 ^^^ r5.get d hd) (xor par (oddAt s d))
    else false

@[inline] def separator6Reg {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Bool :=
  let d5 := Native.idAt data width packedBase 5
  if h5 : d5 < m then
    let d4 := Native.idAt data width packedBase 4
    if h4 : d4 < m then
      let d3 := Native.idAt data width packedBase 3
      if h3 : d3 < m then
        let d2 := Native.idAt data width packedBase 2
        if h2 : d2 < m then
          let d1 := Native.idAt data width packedBase 1
          if h1 : d1 < m then
            let d0 := Native.idAt data width packedBase 0
            if h0 : d0 < m then
              let r0 := P.maskRow.get d0 h0
              let r1 := P.maskRow.get d1 h1
              let r2 := P.maskRow.get d2 h2
              let r3 := P.maskRow.get d3 h3
              let r4 := P.maskRow.get d4 h4
              let r5 := P.maskRow.get d5 h5
              let D0 := s.loc.get d0 h0
              let D1 := s.loc.get d1 h1
              let D2 := s.loc.get d2 h2
              let D3 := s.loc.get d3 h3
              let D4 := s.loc.get d4 h4
              let D5 := s.loc.get d5 h5
              separatorScan6 s data width separatorBase r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5
                separatorCount 0 0 0 0 0 0 false
            else false
          else false
        else false
      else false
    else false
  else false

def separatorScan6Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (D0 D1 D2 D3 D4 D5 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 a3 a4 a5 : UInt32) (par : Bool) : Bool :=
  if hl : left = 0 then par && ((a5 &&& D5) == 0) && ((a4 &&& D4) == 0) && ((a3 &&& D3) == 0) && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  else
    have hb := separator_cursor_bounds data left pos hlp hp hl
    let d := (data[(pos - 1).toNat]'hb.1).toNat
    if hd : d < m then
      separatorScan6Cursor s data r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5
        (left - 1) (pos - 1) hb.2.1 hb.2.2 (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (a3 ^^^ r3.get d hd) (a4 ^^^ r4.get d hd) (a5 ^^^ r5.get d hd) (xor par (oddAt s d))
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

@[inline] def separator6Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) : Bool :=
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  let d5 := Native.idAt data 1 packedBase 5
  if h5 : d5 < m then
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
              let r5 := P.maskRow.get d5 h5
              let D0 := s.loc.get d0 h0
              let D1 := s.loc.get d1 h1
              let D2 := s.loc.get d2 h2
              let D3 := s.loc.get d3 h3
              let D4 := s.loc.get d4 h4
              let D5 := s.loc.get d5 h5
              separatorScan6Cursor s data r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5
                separatorCount.toUInt32 (separatorBase + separatorCount).toUInt32
                (by rw [hl, he]; omega) (by rw [he]; exact hb) 0 0 0 0 0 0 false
            else false
          else false
        else false
      else false
    else false
  else false

/-- Six packed domains use one separator pass; every other input retains the
 existing exact cursor implementation. -/
@[inline] def separatorSix {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat) : Bool :=
  if count = 6 then
    if width = 1 then
      if hb : separatorBase + separatorCount ≤ data.size ∧ data.size < 2 ^ 31 then
        separator6Cursor P s data packedBase separatorBase separatorCount hb.1 hb.2
      else separator6Reg P s data width packedBase separatorBase separatorCount
    else separator6Reg P s data width packedBase separatorBase separatorCount
  else separatorCursor P s data width packedBase separatorBase separatorCount count

end CDCert.V3.Fast32
