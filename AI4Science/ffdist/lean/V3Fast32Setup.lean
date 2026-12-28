import V3NativeSetup
import TwoLevel.ExecFastP6

namespace CDCert.V3.Fast32
open CDCert.Fast

abbrev Vec := TwoLevel.ExecP6.Vec
namespace Vec
abbrev ofFn {α : Type} {n : Nat} (f : Fin n → α) : Vec α n := TwoLevel.ExecP6.Vec.ofFn f
abbrev replicate {α : Type} (n : Nat) (a : α) : Vec α n := TwoLevel.ExecP6.Vec.replicate n a
end Vec

abbrev ColInfo := TwoLevel.ExecP6.ColInfo
abbrev syndBit := TwoLevel.ExecP6.syndBit

/-- One coverage table, in native source-row orientation, plus packed CSR data.
 There is no legacy preprocessing record or second shared-mask matrix. -/
structure Pre (m n : Nat) where
  maskRow : Vec (Vec UInt32 m) m
  touchArr : Vec (Array (Fin n)) m
  csrLen : Nat
  colDet : Vec (Fin m) csrLen
  colBit : Vec UInt32 csrLen
  colInfo : Vec ColInfo n
  hcolStop : ∀ c : Fin n, (colInfo.get c.val c.isLt).stop ≤ csrLen

@[inline] def mask {m n : Nat} (P : Pre m n) (e d : Fin m) : UInt32 :=
  (P.maskRow.get e.val e.isLt).get d.val d.isLt

/-- Decode one CSR segment for cold structural validation and erased proofs. -/
def csrEntries {m n : Nat} (P : Pre m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen) :
    List (Nat × Nat) :=
  if h : idx < stop then
    let hi := Nat.lt_of_lt_of_le h hstop
    ((P.colDet.get idx hi).val, (P.colBit.get idx hi).toNat) ::
      csrEntries P (idx + 1) stop hstop
  else []
termination_by stop - idx

/-- All truncation-sensitive fields are checked against the single canonical
 native preprocessing source. This proposition is decidable without Mathlib. -/
def TablesOK (M : Mx) (N : Native.Pre) (P : Pre M.m M.n) : Prop :=
  (∀ e d : Fin M.m, (mask P e d).toNat = Native.maskAt N e.val d.val) ∧
  (∀ d : Fin M.m, (P.touchArr.get d.val d.isLt).toList.map Fin.val =
    (N.touch.getD d.val #[]).toList) ∧
  (∀ c : Fin M.n,
    let info := P.colInfo.get c.val c.isLt
    csrEntries P info.start info.stop (P.hcolStop c) =
      (N.colBits.getD c.val []).map (fun bit => (bit.1, 1 <<< bit.2))) ∧
  (∀ c : Fin M.n, ∀ d < 192,
    let info := P.colInfo.get c.val c.isLt
    syndBit info.s0 info.s1 info.s2 d.toUInt32 =
      decide (d ∈ M.supp.getD c.val [])) ∧
  (∀ c : Fin M.n, (P.colInfo.get c.val c.isLt).lab.toNat = M.lab.getD c.val 0)

instance (M : Mx) (N : Native.Pre) (P : Pre M.m M.n) : Decidable (TablesOK M N P) := by
  unfold TablesOK
  infer_instance

/-- Convert only canonical native tables. CSR helpers are pure safe building
 blocks; neither the legacy constructor nor legacy checker is called. -/
def mkPre (M : Mx) (N : Native.Pre) : Pre M.m M.n :=
  let maskRow := Vec.ofFn fun e : Fin M.m =>
    Vec.ofFn fun d : Fin M.m => (Native.maskAt N e.val d.val).toUInt32
  let touchArr := Vec.ofFn fun d : Fin M.m =>
    ((N.touch.getD d.val #[]).toList.filterMap fun c =>
      if hc : c < M.n then some (⟨c, hc⟩ : Fin M.n) else none).toArray
  let cols := Array.ofFn fun c : Fin M.n =>
    (N.colBits.getD c.val []).filterMap fun bit =>
      if hd : bit.1 < M.m then
        some ((⟨bit.1, hd⟩ : Fin M.m), (1 <<< bit.2).toUInt32)
      else none
  let (detArr, bitArr, infoArr) :=
    TwoLevel.ExecP6.buildCSRRec M cols 0 #[] #[] (Array.emptyWithCapacity M.n)
  let csrLen := min detArr.size bitArr.size
  let colDet := Vec.ofFn fun i : Fin csrLen =>
    detArr[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))
  let colBit := Vec.ofFn fun i : Fin csrLen =>
    bitArr[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))
  let colInfo : Vec ColInfo M.n := Vec.ofFn fun c : Fin M.n =>
    if hc : c.val < infoArr.size then
      let info := infoArr[c.val]
      { info with start := min info.start csrLen, stop := min info.stop csrLen }
    else ⟨0, 0, 0, 0, 0, 0⟩
  let hcolStop : ∀ c : Fin M.n, (colInfo.get c.val c.isLt).stop ≤ csrLen := by
    intro c
    simp only [colInfo, TwoLevel.ExecP6.Vec.get, TwoLevel.ExecP6.Vec.ofFn, Array.getElem_ofFn]
    split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _
  ⟨maskRow, touchArr, csrLen, colDet, colBit, colInfo, hcolStop⟩

/-- Failed structural validation selects the exact arbitrary-Nat path. -/
def mkChecked (M : Mx) (N : Native.Pre) : Option {P : Pre M.m M.n // TablesOK M N P} :=
  let P := mkPre M N
  if h : TablesOK M N P then some ⟨P, h⟩ else none

end CDCert.V3.Fast32
