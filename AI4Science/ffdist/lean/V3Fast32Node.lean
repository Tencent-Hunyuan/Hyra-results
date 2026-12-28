import V3Fast32State

namespace CDCert.V3.Fast32

section
variable {m n : Nat} (P : Pre m n) (data : ByteArray)
  (leaf : Nat → State m → State m)

mutual
/-- The packed path has at most 192 detectors, hence one-byte detector IDs.
 Every branch uses the maintained local mask and canonical touch order. -/
def node (fuel w : Nat) (s0 : State m) : State m :=
  let s := bump s0
  if !s.ok then s else
  let pos := s.pos.toNat
  if hpos : pos < data.size then
    if data[pos] == 66 then
      let p := pos + 1
      if hp : p < data.size then
        let d := data[p].toNat
        if hd : d < m then
          if syndBit s.s0 s.s1 s.s2 d.toUInt32 then
            match fuel with
            | 0 => fail s
            | fuel + 1 =>
              let mask := s.loc.get d hd
              let row := P.touchArr.get d hd
              let result := kids fuel w row mask 0 (setPos (p + 1).toUInt32 s)
              if result.ok then restoreMask P row mask 0 result else result
          else fail s
        else fail s
      else fail s
    else leaf w s
  else fail s
termination_by (fuel, 0)

/-- Shift the saved immutable parent mask while excluding preceding siblings.
 Buffer writes are guarded at the call site that performs selection. -/
def kids (fuel w : Nat) (row : Array (Fin n)) (mask : UInt32) (k : Nat)
    (s : State m) : State m :=
  if hk : k < row.size then
    if mask == 0 then s
    else if (mask &&& 1) != 0 then
      if w < s.chosenBuf.size then
        let c := row[k]
        let result := node fuel (w + 1) (select P w c s)
        if result.ok then kids fuel w row (mask >>> 1) (k + 1) (deselect P c result)
        else result
      else fail s
    else kids fuel w row (mask >>> 1) (k + 1) s
  else s
termination_by (fuel, row.size + 1 - k)
end

end
end CDCert.V3.Fast32
