import V3Fast32PackUnroll
import V3Fast32ByteCursor

namespace CDCert.V3.Fast32

@[inline] def packId (data : ByteArray) (base offset : UInt32)
    (hsz : data.size < 2 ^ 31) (hb : base.toNat + offset.toNat < data.size) : Nat :=
  have he := ByteCursor.add_exact base offset (by omega)
  (data[(base + offset).toNat]'(by rw [he]; exact hb)).toNat

@[inline] def pack2Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + 2 ≤ data.size) : Bool :=
  let d1 := packId data base 1 hsz (by change base.toNat + 1 < data.size; omega)
  let d0 := packId data base 0 hsz (by change base.toNat + 0 < data.size; omega)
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

@[inline] def pack3Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + 3 ≤ data.size) : Bool :=
  let d2 := packId data base 2 hsz (by change base.toNat + 2 < data.size; omega)
  let d1 := packId data base 1 hsz (by change base.toNat + 1 < data.size; omega)
  let d0 := packId data base 0 hsz (by change base.toNat + 0 < data.size; omega)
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

@[inline] def pack4Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + 4 ≤ data.size) : Bool :=
  let d3 := packId data base 3 hsz (by change base.toNat + 3 < data.size; omega)
  let d2 := packId data base 2 hsz (by change base.toNat + 2 < data.size; omega)
  let d1 := packId data base 1 hsz (by change base.toNat + 1 < data.size; omega)
  let d0 := packId data base 0 hsz (by change base.toNat + 0 < data.size; omega)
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

@[inline] def pack5Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + 5 ≤ data.size) : Bool :=
  let d4 := packId data base 4 hsz (by change base.toNat + 4 < data.size; omega)
  let d3 := packId data base 3 hsz (by change base.toNat + 3 < data.size; omega)
  let d2 := packId data base 2 hsz (by change base.toNat + 2 < data.size; omega)
  let d1 := packId data base 1 hsz (by change base.toNat + 1 < data.size; omega)
  let d0 := packId data base 0 hsz (by change base.toNat + 0 < data.size; omega)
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

@[inline] def pack6Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + 6 ≤ data.size) : Bool :=
  let d5 := packId data base 5 hsz (by change base.toNat + 5 < data.size; omega)
  let d4 := packId data base 4 hsz (by change base.toNat + 4 < data.size; omega)
  let d3 := packId data base 3 hsz (by change base.toNat + 3 < data.size; omega)
  let d2 := packId data base 2 hsz (by change base.toNat + 2 < data.size; omega)
  let d1 := packId data base 1 hsz (by change base.toNat + 1 < data.size; omega)
  let d0 := packId data base 0 hsz (by change base.toNat + 0 < data.size; omega)
  if h5 : d5 < m then
  if h4 : d4 < m then
  if h3 : d3 < m then
  if h2 : d2 < m then
  if h1 : d1 < m then
  if h0 : d0 < m then
    let row5 := P.maskRow.get d5 h5
    let loc5 := s.loc.get d5 h5
    let row4 := P.maskRow.get d4 h4
    let loc4 := s.loc.get d4 h4
    let row3 := P.maskRow.get d3 h3
    let loc3 := s.loc.get d3 h3
    let row2 := P.maskRow.get d2 h2
    let loc2 := s.loc.get d2 h2
    let row1 := P.maskRow.get d1 h1
    let loc1 := s.loc.get d1 h1
    oddAt s d5 &&
    d5 != d4 &&
    (row5.get d4 h4 &&& loc5) == 0 &&
    d5 != d3 &&
    (row5.get d3 h3 &&& loc5) == 0 &&
    d5 != d2 &&
    (row5.get d2 h2 &&& loc5) == 0 &&
    d5 != d1 &&
    (row5.get d1 h1 &&& loc5) == 0 &&
    d5 != d0 &&
    (row5.get d0 h0 &&& loc5) == 0 &&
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
  else false


@[inline] def packCursorBounded {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (count : Nat) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + count ≤ data.size) : Bool :=
  match count with
  | 2 => pack2Cursor P s data base hsz hb
  | 3 => pack3Cursor P s data base hsz hb
  | 4 => pack4Cursor P s data base hsz hb
  | 5 => pack5Cursor P s data base hsz hb
  | 6 => pack6Cursor P s data base hsz hb
  | count => packFast P s data 1 base.toNat count

end CDCert.V3.Fast32
