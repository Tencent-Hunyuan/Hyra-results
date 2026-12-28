import V3Fast32Node
import V3Fast32LeafCursor

namespace CDCert.V3.Fast32

/-- Consume the state and use the branch's erased capacity proof for the chosen
 write. The generated array update has no repeated runtime bounds test. -/
def selectBounded {m n : Nat} (P : Pre m n) (w : Nat) (c : Fin n)
    (s : State m) (hcap : w < s.chosenBuf.size) : State m :=
  let info := P.colInfo.get c.val c.isLt
  match s with
  | ⟨loc, chosen, ds, dom, s0, s1, s2, logm, nodes, pos, ok⟩ =>
    ⟨clearCSR P info.start info.stop (P.hcolStop c) loc,
      chosen.set w c.val.toUInt32 hcap, ds, dom,
      s0 ^^^ info.s0, s1 ^^^ info.s1, s2 ^^^ info.s2, logm ^^^ info.lab,
      nodes, pos, ok⟩

section
variable {m n : Nat} (P : Pre m n) (data : ByteArray)
  (W : Nat) (G : Array (Array Nat)) (out : List (List Nat))
  (hsz : data.size < 2 ^ 31)

mutual
/-- The packed path has at most 192 detectors, hence one-byte detector IDs.
 Every branch uses the maintained local mask and canonical touch order. -/
def nodeDirect (fuel w : Nat) (s0 : State m) : State m :=
  let s := bump s0
  if !s.ok then s else
  let pos := s.pos
  if hpos : pos.toNat < data.size then
    if data[pos.toNat] == 66 then
      let p := pos + 1
      if hp : p.toNat < data.size then
        let d := data[p.toNat].toNat
        if hd : d < m then
          if syndBit s.s0 s.s1 s.s2 d.toUInt32 then
            match fuel with
            | 0 => fail s
            | fuel + 1 =>
              let mask := s.loc.get d hd
              let row := P.touchArr.get d hd
              let result := kidsDirect fuel w row mask 0 (setPos (p + 1) s)
              if result.ok then restoreMask P row mask 0 result else result
          else fail s
        else fail s
      else fail s
    else leafCursorCore P W G out data hsz w s
  else fail s
termination_by (fuel, 0)

/-- Shift the saved immutable parent mask while excluding preceding siblings.
 Buffer writes are guarded at the call site that performs selection. -/
def kidsDirect (fuel w : Nat) (row : Array (Fin n)) (mask : UInt32) (k : Nat)
    (s : State m) : State m :=
  if hk : k < row.size then
    if mask == 0 then s
    else if (mask &&& 1) != 0 then
      if hcap : w < s.chosenBuf.size then
        let c := row[k]
        let result := nodeDirect fuel (w + 1) (selectBounded P w c s hcap)
        if result.ok then kidsDirect fuel w row (mask >>> 1) (k + 1) (deselect P c result)
        else result
      else fail s
    else kidsDirect fuel w row (mask >>> 1) (k + 1) s
  else s
termination_by (fuel, row.size + 1 - k)
end

end
end CDCert.V3.Fast32
