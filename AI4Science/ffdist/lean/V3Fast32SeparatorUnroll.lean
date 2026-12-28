/- Single-pass separator replay for two through five packed domains. -/
import V3Fast32Kernel
import V3NativePack

namespace CDCert.V3.Fast32

/-- Each separator detector is decoded once and contributes to all 2 masks. -/
def separatorScan2 {m : Nat} (s : State m) (data : ByteArray) (width base : Nat)
    (r0 r1 : Vec UInt32 m) (D0 D1 : UInt32) :
    Nat → UInt32 → UInt32 → Bool → Bool
  | 0, a0, a1, par => par && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  | left + 1, a0, a1, par =>
    let d := Native.idAt data width base left
    if hd : d < m then
      separatorScan2 s data width base r0 r1 D0 D1 left
        (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (xor par (oddAt s d))
    else false

@[inline] def separator2Reg {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Bool :=
  let d1 := Native.idAt data width packedBase 1
  if h1 : d1 < m then
    let d0 := Native.idAt data width packedBase 0
    if h0 : d0 < m then
      let r0 := P.maskRow.get d0 h0
      let r1 := P.maskRow.get d1 h1
      let D0 := s.loc.get d0 h0
      let D1 := s.loc.get d1 h1
      separatorScan2 s data width separatorBase r0 r1 D0 D1
        separatorCount 0 0 false
    else false
  else false

/-- Each separator detector is decoded once and contributes to all 3 masks. -/
def separatorScan3 {m : Nat} (s : State m) (data : ByteArray) (width base : Nat)
    (r0 r1 r2 : Vec UInt32 m) (D0 D1 D2 : UInt32) :
    Nat → UInt32 → UInt32 → UInt32 → Bool → Bool
  | 0, a0, a1, a2, par => par && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  | left + 1, a0, a1, a2, par =>
    let d := Native.idAt data width base left
    if hd : d < m then
      separatorScan3 s data width base r0 r1 r2 D0 D1 D2 left
        (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (xor par (oddAt s d))
    else false

@[inline] def separator3Reg {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Bool :=
  let d2 := Native.idAt data width packedBase 2
  if h2 : d2 < m then
    let d1 := Native.idAt data width packedBase 1
    if h1 : d1 < m then
      let d0 := Native.idAt data width packedBase 0
      if h0 : d0 < m then
        let r0 := P.maskRow.get d0 h0
        let r1 := P.maskRow.get d1 h1
        let r2 := P.maskRow.get d2 h2
        let D0 := s.loc.get d0 h0
        let D1 := s.loc.get d1 h1
        let D2 := s.loc.get d2 h2
        separatorScan3 s data width separatorBase r0 r1 r2 D0 D1 D2
          separatorCount 0 0 0 false
      else false
    else false
  else false

/-- Each separator detector is decoded once and contributes to all 4 masks. -/
def separatorScan4 {m : Nat} (s : State m) (data : ByteArray) (width base : Nat)
    (r0 r1 r2 r3 : Vec UInt32 m) (D0 D1 D2 D3 : UInt32) :
    Nat → UInt32 → UInt32 → UInt32 → UInt32 → Bool → Bool
  | 0, a0, a1, a2, a3, par => par && ((a3 &&& D3) == 0) && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  | left + 1, a0, a1, a2, a3, par =>
    let d := Native.idAt data width base left
    if hd : d < m then
      separatorScan4 s data width base r0 r1 r2 r3 D0 D1 D2 D3 left
        (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (a3 ^^^ r3.get d hd) (xor par (oddAt s d))
    else false

@[inline] def separator4Reg {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Bool :=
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
          let D0 := s.loc.get d0 h0
          let D1 := s.loc.get d1 h1
          let D2 := s.loc.get d2 h2
          let D3 := s.loc.get d3 h3
          separatorScan4 s data width separatorBase r0 r1 r2 r3 D0 D1 D2 D3
            separatorCount 0 0 0 0 false
        else false
      else false
    else false
  else false

/-- Each separator detector is decoded once and contributes to all 5 masks. -/
def separatorScan5 {m : Nat} (s : State m) (data : ByteArray) (width base : Nat)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (D0 D1 D2 D3 D4 : UInt32) :
    Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Bool → Bool
  | 0, a0, a1, a2, a3, a4, par => par && ((a4 &&& D4) == 0) && ((a3 &&& D3) == 0) && ((a2 &&& D2) == 0) && ((a1 &&& D1) == 0) && ((a0 &&& D0) == 0)
  | left + 1, a0, a1, a2, a3, a4, par =>
    let d := Native.idAt data width base left
    if hd : d < m then
      separatorScan5 s data width base r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 left
        (a0 ^^^ r0.get d hd) (a1 ^^^ r1.get d hd) (a2 ^^^ r2.get d hd) (a3 ^^^ r3.get d hd) (a4 ^^^ r4.get d hd) (xor par (oddAt s d))
    else false

@[inline] def separator5Reg {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Bool :=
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
            let D0 := s.loc.get d0 h0
            let D1 := s.loc.get d1 h1
            let D2 := s.loc.get d2 h2
            let D3 := s.loc.get d3 h3
            let D4 := s.loc.get d4 h4
            separatorScan5 s data width separatorBase r0 r1 r2 r3 r4 D0 D1 D2 D3 D4
              separatorCount 0 0 0 0 0 false
          else false
        else false
      else false
    else false
  else false

/-- Combined range, odd-syndrome, and separation test. Larger packings retain
 the exact generic kernels. -/
@[inline] def separatorFast {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat) : Bool :=
  match count with
  | 2 => separator2Reg P s data width packedBase separatorBase separatorCount
  | 3 => separator3Reg P s data width packedBase separatorBase separatorCount
  | 4 => separator4Reg P s data width packedBase separatorBase separatorCount
  | 5 => separator5Reg P s data width packedBase separatorBase separatorCount
  | _ => Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount count

end CDCert.V3.Fast32
