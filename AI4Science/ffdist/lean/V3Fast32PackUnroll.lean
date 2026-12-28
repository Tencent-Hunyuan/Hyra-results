/- Register-unrolled fixed-byte packing for the dominant small counts. -/
import V3Fast32Kernel

namespace CDCert.V3.Fast32

@[inline] def pack2 {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : Bool :=
  let d1 := Native.idAt data width base 1
  let d0 := Native.idAt data width base 0
  if h1 : d1 < m then
  if h0 : d0 < m then
    let row1 := P.maskRow.get d1 h1
    let loc1 := s.loc.get d1 h1
    oddAt s d1 &&
    d1 != d0 &&
    (row1.get d0 h0 &&& loc1) == 0 &&
    oddAt s d0
  else false
  else false

@[inline] def pack3 {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : Bool :=
  let d2 := Native.idAt data width base 2
  let d1 := Native.idAt data width base 1
  let d0 := Native.idAt data width base 0
  if h2 : d2 < m then
  if h1 : d1 < m then
  if h0 : d0 < m then
    let row2 := P.maskRow.get d2 h2
    let loc2 := s.loc.get d2 h2
    let row1 := P.maskRow.get d1 h1
    let loc1 := s.loc.get d1 h1
    oddAt s d2 &&
    d2 != d1 &&
    (row2.get d1 h1 &&& loc2) == 0 &&
    d2 != d0 &&
    (row2.get d0 h0 &&& loc2) == 0 &&
    oddAt s d1 &&
    d1 != d0 &&
    (row1.get d0 h0 &&& loc1) == 0 &&
    oddAt s d0
  else false
  else false
  else false

@[inline] def pack4 {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : Bool :=
  let d3 := Native.idAt data width base 3
  let d2 := Native.idAt data width base 2
  let d1 := Native.idAt data width base 1
  let d0 := Native.idAt data width base 0
  if h3 : d3 < m then
  if h2 : d2 < m then
  if h1 : d1 < m then
  if h0 : d0 < m then
    let row3 := P.maskRow.get d3 h3
    let loc3 := s.loc.get d3 h3
    let row2 := P.maskRow.get d2 h2
    let loc2 := s.loc.get d2 h2
    let row1 := P.maskRow.get d1 h1
    let loc1 := s.loc.get d1 h1
    oddAt s d3 &&
    d3 != d2 &&
    (row3.get d2 h2 &&& loc3) == 0 &&
    d3 != d1 &&
    (row3.get d1 h1 &&& loc3) == 0 &&
    d3 != d0 &&
    (row3.get d0 h0 &&& loc3) == 0 &&
    oddAt s d2 &&
    d2 != d1 &&
    (row2.get d1 h1 &&& loc2) == 0 &&
    d2 != d0 &&
    (row2.get d0 h0 &&& loc2) == 0 &&
    oddAt s d1 &&
    d1 != d0 &&
    (row1.get d0 h0 &&& loc1) == 0 &&
    oddAt s d0
  else false
  else false
  else false
  else false

@[inline] def pack5 {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : Bool :=
  let d4 := Native.idAt data width base 4
  let d3 := Native.idAt data width base 3
  let d2 := Native.idAt data width base 2
  let d1 := Native.idAt data width base 1
  let d0 := Native.idAt data width base 0
  if h4 : d4 < m then
  if h3 : d3 < m then
  if h2 : d2 < m then
  if h1 : d1 < m then
  if h0 : d0 < m then
    let row4 := P.maskRow.get d4 h4
    let loc4 := s.loc.get d4 h4
    let row3 := P.maskRow.get d3 h3
    let loc3 := s.loc.get d3 h3
    let row2 := P.maskRow.get d2 h2
    let loc2 := s.loc.get d2 h2
    let row1 := P.maskRow.get d1 h1
    let loc1 := s.loc.get d1 h1
    oddAt s d4 &&
    d4 != d3 &&
    (row4.get d3 h3 &&& loc4) == 0 &&
    d4 != d2 &&
    (row4.get d2 h2 &&& loc4) == 0 &&
    d4 != d1 &&
    (row4.get d1 h1 &&& loc4) == 0 &&
    d4 != d0 &&
    (row4.get d0 h0 &&& loc4) == 0 &&
    oddAt s d3 &&
    d3 != d2 &&
    (row3.get d2 h2 &&& loc3) == 0 &&
    d3 != d1 &&
    (row3.get d1 h1 &&& loc3) == 0 &&
    d3 != d0 &&
    (row3.get d0 h0 &&& loc3) == 0 &&
    oddAt s d2 &&
    d2 != d1 &&
    (row2.get d1 h1 &&& loc2) == 0 &&
    d2 != d0 &&
    (row2.get d0 h0 &&& loc2) == 0 &&
    oddAt s d1 &&
    d1 != d0 &&
    (row1.get d0 h0 &&& loc1) == 0 &&
    oddAt s d0
  else false
  else false
  else false
  else false
  else false

@[inline] def packFast {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base count : Nat) : Bool :=
  match count with
  | 2 => pack2 P s data width base
  | 3 => pack3 P s data width base
  | 4 => pack4 P s data width base
  | 5 => pack5 P s data width base
  | count => packBytes P s data width base count

end CDCert.V3.Fast32
