/-
TwoLevel/ExecFastP6.lean — Bitmask-refined PL-Fast executable core (proved sound in TwoLevel/FastP6Main.lean).
Pure total safe Lean 4 (zero unsafe/partial/extern/sorry), combining all C-IR-driven wins:
 1. Proof-indexed `Vec` arrays (`lean_array_fget_borrowed` / `lean_array_fset`, ZERO bounds checks).
 2. Packed scalar `ColInfo` struct (`Array ColInfo`, ZERO `Array UInt64` boxing), `@[inline] deselP6`.
 3. Register-only fast paths for small-n `P` leaves (`n = 2, 3, 4, 5` = 88.4% of P) AND
 register-only fast paths for small-n `S` leaves (`n = 3, 4, 5` = 93.6% of S):
 d0..d4 and D0..D4 live entirely in CPU registers (zero dsBuf/domBuf swaps, zero Array.set, zero scanB32 calls).
 4. Automatic fallback to proved `ExecF.task1` if `max_touch > 32`, `M.m = 0`, `M.m > 192`, `M.n = 0`, `M.k > 64`, or `data.size >= 2^31`.
-/
import TwoLevel.ExecFastCore

namespace CDCert
namespace TwoLevel
namespace ExecP6
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## Proof-indexed 64-bit packed varint decoder -/

@[inline] def rdvNone : UInt64 := 0xFFFFFFFFFFFFFFFF

def rdv64Slow (data : ByteArray) (pn : Nat) : UInt64 :=
  match Exec.rdv data pn with
  | none => rdvNone
  | some (v, q) =>
    if v < 2147483648 && q < 2147483648 then
      v.toUInt64 ||| (q.toUInt64 <<< 32)
    else rdvNone

@[inline] def rdv64 (data : ByteArray) (p : UInt32) : UInt64 :=
  let pn := p.toNat
  if h0 : pn < data.size then
    let b0 := (data[pn]).toUInt32
    if b0 < 128 then
      b0.toUInt64 ||| ((p + 1).toUInt64 <<< 32)
    else
      let pn1 := pn + 1
      if h1 : pn1 < data.size then
        let b1 := (data[pn1]).toUInt32
        if b1 < 128 then
          let v : UInt32 := (b0 &&& (0x7f : UInt32)) ||| (b1 <<< (7 : UInt32))
          v.toUInt64 ||| ((p + 2).toUInt64 <<< 32)
        else
          rdv64Slow data pn
      else rdvNone
  else rdvNone

@[inline] def rdvVal (r : UInt64) : UInt32 := r.toUInt32
@[inline] def rdvPos (r : UInt64) : UInt32 := (r >>> 32).toUInt32

/-! ## 192-bit syndrome bitmask helpers -/

@[inline] def syndBit (s0 s1 s2 : UInt64) (d : UInt32) : Bool :=
  if d < 64 then ((s0 >>> d.toUInt64) &&& 1) != 0
  else if d < 128 then ((s1 >>> (d - 64).toUInt64) &&& 1) != 0
  else ((s2 >>> (d - 128).toUInt64) &&& 1) != 0

def initSynd3Aux (synd : ByteArray) : Nat → UInt64 → UInt64 → UInt64 → UInt64 × UInt64 × UInt64
  | 0, s0, s1, s2 => (s0, s1, s2)
  | d + 1, s0, s1, s2 =>
    if synd.get! d == 1 then
      if d < 64 then initSynd3Aux synd d (s0 ||| ((1 : UInt64) <<< d.toUInt64)) s1 s2
      else if d < 128 then initSynd3Aux synd d s0 (s1 ||| ((1 : UInt64) <<< (d - 64).toUInt64)) s2
      else if d < 192 then initSynd3Aux synd d s0 s1 (s2 ||| ((1 : UInt64) <<< (d - 128).toUInt64))
      else initSynd3Aux synd d s0 s1 s2
    else initSynd3Aux synd d s0 s1 s2

def initSynd3 (m : Nat) (synd : ByteArray) : UInt64 × UInt64 × UInt64 :=
  initSynd3Aux synd m 0 0 0

/-! ## Packed scalar ColInfo & erased-size Vec -/

structure ColInfo where
  start : Nat
  stop : Nat
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  lab : UInt64

structure Vec (α : Type) (n : Nat) where
  data : Array α
  hsz : data.size = n

@[inline] def Vec.get {α : Type} {n : Nat} (v : Vec α n) (i : Nat) (h : i < n) : α :=
  v.data[i]'(v.hsz.symm ▸ h)

@[inline] def Vec.set {α : Type} {n : Nat} (v : Vec α n) (i : Nat) (x : α) (h : i < n) : Vec α n :=
  ⟨v.data.set i x (v.hsz.symm ▸ h), by simp [v.hsz]⟩

def Vec.ofFn {α : Type} {n : Nat} (f : Fin n → α) : Vec α n :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

def Vec.replicate {α : Type} (n : Nat) (a : α) : Vec α n :=
  ⟨Array.replicate n a, Array.size_replicate⟩

/-! ## Precomputed proof-indexed tables -/

structure PreP6 (m n : Nat) where
  ok32 : Bool
  covRow : Vec (Vec UInt32 m) m
  sharedRow : Vec (Vec UInt32 m) m
  touchArr : Vec (Array (Fin n)) m
  csrLen : Nat
  colDet : Vec (Fin m) csrLen
  colBit : Vec UInt32 csrLen
  colInfo : Vec ColInfo n
  hcolStop : ∀ (c : Fin n), (colInfo.get c.val c.isLt).stop ≤ csrLen
  fpre : Pre

def maxTouchLen (touch : Array (List Nat)) : Nat :=
  touch.foldl (fun acc l => max acc l.length) 0

def pmask32 (p : Nat → Bool) : List Nat → UInt32 → UInt32 → UInt32
  | [], _, acc => acc
  | c :: cs, bit, acc => pmask32 p cs (bit <<< 1) (if p c then acc ||| bit else acc)

def addTouchBits {m : Nat} (n : Nat) (d : Fin m) :
    List Nat → UInt32 → Array (List (Fin m × UInt32)) → Array (List (Fin m × UInt32))
  | [], _, acc => acc
  | c :: cs, bit, acc =>
    let acc' := if c < n then acc.modify c (fun l => (d, bit) :: l) else acc
    addTouchBits n d cs (bit <<< 1) acc'

def buildColLists (M : Mx) : Nat → Array (List (Fin M.m × UInt32)) → Array (List (Fin M.m × UInt32))
  | 0, acc => acc
  | d + 1, acc =>
    let acc' :=
      if hd : d < M.m then addTouchBits M.n ⟨d, hd⟩ (M.touch.getD d []) 1 acc
      else acc
    buildColLists M d acc'

def appendColEntries {m : Nat} : List (Fin m × UInt32) →
    Array (Fin m) → Array UInt32 → UInt64 → UInt64 → UInt64 →
    Array (Fin m) × Array UInt32 × UInt64 × UInt64 × UInt64
  | [], det, bits, s0, s1, s2 => (det, bits, s0, s1, s2)
  | (df, b) :: rest, det, bits, s0, s1, s2 =>
    let d := df.val
    let s0' := if d < 64 then s0 ^^^ ((1 : UInt64) <<< d.toUInt64) else s0
    let s1' := if 64 ≤ d && d < 128 then s1 ^^^ ((1 : UInt64) <<< (d - 64).toUInt64) else s1
    let s2' := if 128 ≤ d && d < 192 then s2 ^^^ ((1 : UInt64) <<< (d - 128).toUInt64) else s2
    appendColEntries rest (det.push df) (bits.push b) s0' s1' s2'

def buildCSRRec (M : Mx) (cols : Array (List (Fin M.m × UInt32))) (c : Nat)
    (det : Array (Fin M.m)) (bits : Array UInt32) (infos : Array ColInfo) :
    Array (Fin M.m) × Array UInt32 × Array ColInfo :=
  if h : c < M.n then
    let start := det.size
    let (det', bits', s0, s1, s2) := appendColEntries (cols.getD c []) det bits 0 0 0
    let stop := det'.size
    let infos' := infos.push ⟨start, stop, s0, s1, s2, (M.lab.getD c 0).toUInt64⟩
    buildCSRRec M cols (c + 1) det' bits' infos'
  else (det, bits, infos)
termination_by M.n - c

def mkPreP6 (M : Mx) : PreP6 M.m M.n :=
  let fp := mkPre M
  let ok32 := maxTouchLen M.touch ≤ 32 && M.m ≤ 192 && M.k ≤ 64 &&
    M.lab.all (fun x => decide (x < 18446744073709551616))
  let covRow : Vec (Vec UInt32 M.m) M.m := Vec.ofFn fun d =>
    Vec.ofFn fun e => (fp.covT.getD (e.val * M.m + d.val) 0).toUInt32
  let sharedRow : Vec (Vec UInt32 M.m) M.m := Vec.ofFn fun d =>
    let td := M.touch.getD d.val []
    Vec.ofFn fun a =>
      if a.val != d.val then
        let ta := M.touch.getD a.val []
        pmask32 (fun c => ta.contains c) td 1 0
      else 0
  let touchArr : Vec (Array (Fin M.n)) M.m := Vec.ofFn fun d =>
    ((M.touch.getD d.val []).filterMap fun c =>
      if hc : c < M.n then some ⟨c, hc⟩ else none).toArray
  let cols := buildColLists M M.m (Array.replicate M.n [])
  let (detArr, bitArr, infoArr) := buildCSRRec M cols 0 #[] #[] (Array.emptyWithCapacity M.n)
  let csrLen := min detArr.size bitArr.size
  let colDet : Vec (Fin M.m) csrLen := Vec.ofFn fun i =>
    detArr[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))
  let colBit : Vec UInt32 csrLen := Vec.ofFn fun i =>
    bitArr[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))
  let colInfo : Vec ColInfo M.n := Vec.ofFn fun c =>
    if hc : c.val < infoArr.size then
      let ci := infoArr[c.val]
      ⟨min ci.start csrLen, min ci.stop csrLen, ci.s0, ci.s1, ci.s2, ci.lab⟩
    else ⟨0, 0, 0, 0, 0, 0⟩
  let hcolStop : ∀ (c : Fin M.n), (colInfo.get c.val c.isLt).stop ≤ csrLen := by
    intro c
    simp only [colInfo, Vec.get, Vec.ofFn, Array.getElem_ofFn]
    split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _
  ⟨ok32, covRow, sharedRow, touchArr, csrLen, colDet, colBit, colInfo, hcolStop, fp⟩

def availMask32 (avail : ByteArray) : List Nat → UInt32 → UInt32 → UInt32
  | [], _, acc => acc
  | c :: cs, bit, acc =>
    availMask32 avail cs (bit <<< 1) (if avail.get! c == 1 then acc ||| bit else acc)

def initLoc (M : Mx) (avail : ByteArray) : Vec UInt32 M.m :=
  Vec.ofFn fun d => availMask32 avail (M.touch.getD d.val []) 1 0

/-! ## Proof-indexed general inner loops -/

def scanB32 {m : Nat} (crow : Vec UInt32 m) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (n : Nat) (hn : n ≤ m) (i j : Nat) (par : UInt8) : UInt8 :=
  if hj : j < n then
    if j == i then scanB32 crow ds D n hn i (j + 1) par else
    let hjm : j < m := Nat.lt_of_lt_of_le hj hn
    let Dj := D.get j hjm
    let e := ds.get j hjm
    let x := crow.get e.val e.isLt &&& Dj
    if x == 0 then scanB32 crow ds D n hn i (j + 1) par
    else if x == Dj then scanB32 crow ds D n hn i (j + 1) (par ^^^ 1)
    else 2
  else par
termination_by n - j

def anyDomZero {m : Nat} (D : Vec UInt32 m) (n : Nat) (hn : n ≤ m) (j : Nat) : Bool :=
  if hj : j < n then
    if D.get j (Nat.lt_of_lt_of_le hj hn) == 0 then true else anyDomZero D n hn (j + 1)
  else false
termination_by n - j

def nodupAndPairOK {m : Nat} (srow : Vec UInt32 m) (locd : UInt32) (ds : Vec (Fin m) m)
    (d : Nat) (k : Nat) (hk : k ≤ m) (j : Nat) : Bool :=
  if hj : j < k then
    let a := ds.get j (Nat.lt_of_lt_of_le hj hk)
    if a.val == d then false
    else if (locd &&& srow.get a.val a.isLt) != 0 then false
    else nodupAndPairOK srow locd ds d k hk (j + 1)
  else true
termination_by k - j

/-! ## Ultra-compact 4-object-field state -/

structure StP6 (m : Nat) where
  loc : Vec UInt32 m
  chosenBuf : Array UInt32
  dsBuf : Vec (Fin m) m
  domBuf : Vec UInt32 m
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  logm : UInt64
  nodes : UInt64
  pos : UInt32
  ok : Bool

def chosenToList (buf : Array UInt32) : Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc => chosenToList buf i ((buf.getD i 0).toNat :: acc)

def fillChosenBuf : Nat → List Nat → Array UInt32 → Array UInt32
  | _, [], buf => buf
  | i, c :: cs, buf => fillChosenBuf (i + 1) cs (buf.set! i c.toUInt32)

def initChosenBuf (cap : Nat) (chosen : List Nat) : Array UInt32 :=
  fillChosenBuf 0 chosen.reverse (Array.replicate cap 0)

/-! ## Proof-indexed CSR loops & inlined deselP6 -/

def clearColCSR {m n : Nat} (P : PreP6 m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen) (loc : Vec UInt32 m) : Vec UInt32 m :=
  if h : idx < stop then
    let hi : idx < P.csrLen := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    let old := loc.get d.val d.isLt
    clearColCSR P (idx + 1) stop hstop (loc.set d.val (old &&& (~~~bit)) d.isLt)
  else loc
termination_by stop - idx

def restoreColCSR {m n : Nat} (P : PreP6 m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen) (loc : Vec UInt32 m) : Vec UInt32 m :=
  if h : idx < stop then
    let hi : idx < P.csrLen := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    let old := loc.get d.val d.isLt
    restoreColCSR P (idx + 1) stop hstop (loc.set d.val (old ||| bit) d.isLt)
  else loc
termination_by stop - idx

def selP6 {m n : Nat} (P : PreP6 m n) (w : Nat) (c : Fin n) (st : StP6 m) : StP6 m :=
  let info := P.colInfo.get c.val c.isLt
  let hstop := P.hcolStop c
  match st with
  | ⟨loc, cbuf, dsBuf, domBuf, s0, s1, s2, logm, nodes, pos, ok⟩ =>
    ⟨clearColCSR P info.start info.stop hstop loc, cbuf.set! w c.val.toUInt32, dsBuf, domBuf,
     s0 ^^^ info.s0, s1 ^^^ info.s1, s2 ^^^ info.s2, logm ^^^ info.lab, nodes, pos, ok⟩

def deselP6 {m n : Nat} (P : PreP6 m n) (c : Fin n) (st : StP6 m) : StP6 m :=
  let info := P.colInfo.get c.val c.isLt
  match st with
  | ⟨loc, cbuf, dsBuf, domBuf, s0, s1, s2, logm, nodes, pos, ok⟩ =>
    ⟨loc, cbuf, dsBuf, domBuf,
     s0 ^^^ info.s0, s1 ^^^ info.s1, s2 ^^^ info.s2, logm ^^^ info.lab, nodes, pos, ok⟩

def restoreMaskLoop {m n : Nat} (P : PreP6 m n) (tarr : Array (Fin n)) (mask : UInt32) (k : Nat) (loc : Vec UInt32 m) : Vec UInt32 m :=
  if hk : k < tarr.size then
    if mask == 0 then loc
    else if (mask &&& 1) != 0 then
      let c := tarr[k]
      let info := P.colInfo.get c.val c.isLt
      restoreMaskLoop P tarr (mask >>> 1) (k + 1) (restoreColCSR P info.start info.stop (P.hcolStop c) loc)
    else
      restoreMaskLoop P tarr (mask >>> 1) (k + 1) loc
  else loc
termination_by tarr.size - k

/-! ## Register-only fast paths for small-n P leaves (n = 2, 3, 4, 5 = 88.4% of P) -/

@[inline] def fail6 {m : Nat} (st : StP6 m) : StP6 m := { st with ok := false }

def checkP2 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) == 0 then { st with pos := p2 } else fail6 st
    else fail6 st
  else fail6 st

def checkP3 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) != 0 then fail6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then fail6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if !syndBit st.s0 st.s1 st.s2 d2u || d2u == d0u || d2u == d1u then fail6 st else
        let loc2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (loc2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) == 0 then { st with pos := p3 } else fail6 st
      else fail6 st
    else fail6 st
  else fail6 st

def checkP4 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) != 0 then fail6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then fail6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if !syndBit st.s0 st.s1 st.s2 d2u || d2u == d0u || d2u == d1u then fail6 st else
        let loc2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (loc2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then fail6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then fail6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if !syndBit st.s0 st.s1 st.s2 d3u || d3u == d0u || d3u == d1u || d3u == d2u then fail6 st else
          let loc3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (loc3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) == 0 then
            { st with pos := p4 }
          else fail6 st
        else fail6 st
      else fail6 st
    else fail6 st
  else fail6 st

def checkP5 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) != 0 then fail6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then fail6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if !syndBit st.s0 st.s1 st.s2 d2u || d2u == d0u || d2u == d1u then fail6 st else
        let loc2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (loc2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then fail6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then fail6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if !syndBit st.s0 st.s1 st.s2 d3u || d3u == d0u || d3u == d1u || d3u == d2u then fail6 st else
          let loc3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (loc3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) != 0 then fail6 st else
          let r4 := rdv64 data p4
          if r4 == rdvNone then fail6 st else
          let d4u := rdvVal r4; let p5 := rdvPos r4
          if h4 : d4u.toNat < m then
            if !syndBit st.s0 st.s1 st.s2 d4u || d4u == d0u || d4u == d1u || d4u == d2u || d4u == d3u then fail6 st else
            let loc4 := st.loc.get d4u.toNat h4
            let sh4 := P.sharedRow.get d4u.toNat h4
            if (loc4 &&& (sh4.get d0u.toNat h0 ||| sh4.get d1u.toNat h1 ||| sh4.get d2u.toNat h2 ||| sh4.get d3u.toNat h3)) == 0 then
              { st with pos := p5 }
            else fail6 st
          else fail6 st
        else fail6 st
      else fail6 st
    else fail6 st
  else fail6 st

/-! ## Register-only fast paths for small-n S leaves (n = 3, 4, 5 = 93.6% of S!) -/

/-- Check one register domain (cov, D) against current parity (0/1); returns 2 if mixed. -/
@[inline] def chk1 (cov D : UInt32) (par : UInt8) : UInt8 :=
  let x := cov &&& D
  if x == 0 then par else if x == D then par ^^^ 1 else 2

/-- Filter one register domain (cov, D) given tgt and par. -/
@[inline] def filt1 (cov D : UInt32) (tgt par : UInt8) : UInt32 :=
  let cv := cov &&& D
  if tgt != par then cv else D ^^^ cv

def stepsS3 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (d0 d1 d2 : Fin m)
    (D0 D1 D2 : UInt32) (rem : Nat) (p : UInt32) (st : StP6 m) : StP6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then fail6 st else
    let tdu := rdvVal rtd; let p5 := rdvPos rtd
    if htd : tdu.toNat < m then
      if D0 == 0 || D1 == 0 || D2 == 0 then { st with pos := p5 } else
      let cr := P.covRow.get tdu.toNat htd
      let par0 := chk1 (cr.get d0.val d0.isLt) D0 0
      if par0 == 2 then fail6 st else
      let par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
      if par1 == 2 then fail6 st else
      let par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
      if par2 != 2 && par2 != (if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0) then { st with pos := p5 } else fail6 st
    else fail6 st
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then fail6 st else
    let du := rdvVal r1; let p1 := rdvPos r1
    let r2 := rdv64 data p1
    if r2 == rdvNone then fail6 st else
    let iu := rdvVal r2; let p2 := rdvPos r2
    if hd : du.toNat < m then
      let cr := P.covRow.get du.toNat hd
      let tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
      if iu == 0 then
        let par := chk1 (cr.get d1.val d1.isLt) D1 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        stepsS3 P data d0 d1 d2 (filt1 (cr.get d0.val d0.isLt) D0 tgt par) D1 D2 rem' p2 st
      else if iu == 1 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        stepsS3 P data d0 d1 d2 D0 (filt1 (cr.get d1.val d1.isLt) D1 tgt par) D2 rem' p2 st
      else if iu == 2 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then fail6 st else
        stepsS3 P data d0 d1 d2 D0 D1 (filt1 (cr.get d2.val d2.isLt) D2 tgt par) rem' p2 st
      else fail6 st
    else fail6 st

def checkS3 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let D0 := st.loc.get d0u.toNat h0
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let D1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (D1 &&& sh1.get d0u.toNat h0) != 0 then fail6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then fail6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if !syndBit st.s0 st.s1 st.s2 d2u || d2u == d0u || d2u == d1u then fail6 st else
        let D2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (D2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then fail6 st else
        let rns := rdv64 data p3
        if rns == rdvNone then fail6 st else
        stepsS3 P data ⟨d0u.toNat, h0⟩ ⟨d1u.toNat, h1⟩ ⟨d2u.toNat, h2⟩ D0 D1 D2 (rdvVal rns).toNat (rdvPos rns) st
      else fail6 st
    else fail6 st
  else fail6 st

def stepsS4 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (d0 d1 d2 d3 : Fin m)
    (D0 D1 D2 D3 : UInt32) (rem : Nat) (p : UInt32) (st : StP6 m) : StP6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then fail6 st else
    let tdu := rdvVal rtd; let p5 := rdvPos rtd
    if htd : tdu.toNat < m then
      if D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 then { st with pos := p5 } else
      let cr := P.covRow.get tdu.toNat htd
      let par := chk1 (cr.get d0.val d0.isLt) D0 0
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d1.val d1.isLt) D1 par
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d2.val d2.isLt) D2 par
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d3.val d3.isLt) D3 par
      if par != 2 && par != (if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0) then { st with pos := p5 } else fail6 st
    else fail6 st
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then fail6 st else
    let du := rdvVal r1; let p1 := rdvPos r1
    let r2 := rdv64 data p1
    if r2 == rdvNone then fail6 st else
    let iu := rdvVal r2; let p2 := rdvPos r2
    if hd : du.toNat < m then
      let cr := P.covRow.get du.toNat hd
      let tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
      if iu == 0 then
        let par := chk1 (cr.get d1.val d1.isLt) D1 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        stepsS4 P data d0 d1 d2 d3 (filt1 (cr.get d0.val d0.isLt) D0 tgt par) D1 D2 D3 rem' p2 st
      else if iu == 1 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        stepsS4 P data d0 d1 d2 d3 D0 (filt1 (cr.get d1.val d1.isLt) D1 tgt par) D2 D3 rem' p2 st
      else if iu == 2 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        stepsS4 P data d0 d1 d2 d3 D0 D1 (filt1 (cr.get d2.val d2.isLt) D2 tgt par) D3 rem' p2 st
      else if iu == 3 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        stepsS4 P data d0 d1 d2 d3 D0 D1 D2 (filt1 (cr.get d3.val d3.isLt) D3 tgt par) rem' p2 st
      else fail6 st
    else fail6 st

def checkS4 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let D0 := st.loc.get d0u.toNat h0
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let D1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (D1 &&& sh1.get d0u.toNat h0) != 0 then fail6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then fail6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if !syndBit st.s0 st.s1 st.s2 d2u || d2u == d0u || d2u == d1u then fail6 st else
        let D2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (D2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then fail6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then fail6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if !syndBit st.s0 st.s1 st.s2 d3u || d3u == d0u || d3u == d1u || d3u == d2u then fail6 st else
          let D3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (D3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) != 0 then fail6 st else
          let rns := rdv64 data p4
          if rns == rdvNone then fail6 st else
          stepsS4 P data ⟨d0u.toNat, h0⟩ ⟨d1u.toNat, h1⟩ ⟨d2u.toNat, h2⟩ ⟨d3u.toNat, h3⟩
            D0 D1 D2 D3 (rdvVal rns).toNat (rdvPos rns) st
        else fail6 st
      else fail6 st
    else fail6 st
  else fail6 st

def stepsS5 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (d0 d1 d2 d3 d4 : Fin m)
    (D0 D1 D2 D3 D4 : UInt32) (rem : Nat) (p : UInt32) (st : StP6 m) : StP6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then fail6 st else
    let tdu := rdvVal rtd; let p5 := rdvPos rtd
    if htd : tdu.toNat < m then
      if D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 || D4 == 0 then { st with pos := p5 } else
      let cr := P.covRow.get tdu.toNat htd
      let par := chk1 (cr.get d0.val d0.isLt) D0 0
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d1.val d1.isLt) D1 par
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d2.val d2.isLt) D2 par
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d3.val d3.isLt) D3 par
      if par == 2 then fail6 st else
      let par := chk1 (cr.get d4.val d4.isLt) D4 par
      if par != 2 && par != (if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0) then { st with pos := p5 } else fail6 st
    else fail6 st
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then fail6 st else
    let du := rdvVal r1; let p1 := rdvPos r1
    let r2 := rdv64 data p1
    if r2 == rdvNone then fail6 st else
    let iu := rdvVal r2; let p2 := rdvPos r2
    if hd : du.toNat < m then
      let cr := P.covRow.get du.toNat hd
      let tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
      if iu == 0 then
        let par := chk1 (cr.get d1.val d1.isLt) D1 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then fail6 st else
        stepsS5 P data d0 d1 d2 d3 d4 (filt1 (cr.get d0.val d0.isLt) D0 tgt par) D1 D2 D3 D4 rem' p2 st
      else if iu == 1 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then fail6 st else
        stepsS5 P data d0 d1 d2 d3 d4 D0 (filt1 (cr.get d1.val d1.isLt) D1 tgt par) D2 D3 D4 rem' p2 st
      else if iu == 2 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then fail6 st else
        stepsS5 P data d0 d1 d2 d3 d4 D0 D1 (filt1 (cr.get d2.val d2.isLt) D2 tgt par) D3 D4 rem' p2 st
      else if iu == 3 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then fail6 st else
        stepsS5 P data d0 d1 d2 d3 d4 D0 D1 D2 (filt1 (cr.get d3.val d3.isLt) D3 tgt par) D4 rem' p2 st
      else if iu == 4 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then fail6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then fail6 st else
        stepsS5 P data d0 d1 d2 d3 d4 D0 D1 D2 D3 (filt1 (cr.get d4.val d4.isLt) D4 tgt par) rem' p2 st
      else fail6 st
    else fail6 st

def checkS5 {m n : Nat} (P : PreP6 m n) (data : ByteArray) (p : UInt32) (st : StP6 m) : StP6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then fail6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if !syndBit st.s0 st.s1 st.s2 d0u then fail6 st else
    let D0 := st.loc.get d0u.toNat h0
    let r1 := rdv64 data p1
    if r1 == rdvNone then fail6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if !syndBit st.s0 st.s1 st.s2 d1u || d1u == d0u then fail6 st else
      let D1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (D1 &&& sh1.get d0u.toNat h0) != 0 then fail6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then fail6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if !syndBit st.s0 st.s1 st.s2 d2u || d2u == d0u || d2u == d1u then fail6 st else
        let D2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (D2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then fail6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then fail6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if !syndBit st.s0 st.s1 st.s2 d3u || d3u == d0u || d3u == d1u || d3u == d2u then fail6 st else
          let D3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (D3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) != 0 then fail6 st else
          let r4 := rdv64 data p4
          if r4 == rdvNone then fail6 st else
          let d4u := rdvVal r4; let p5 := rdvPos r4
          if h4 : d4u.toNat < m then
            if !syndBit st.s0 st.s1 st.s2 d4u || d4u == d0u || d4u == d1u || d4u == d2u || d4u == d3u then fail6 st else
            let D4 := st.loc.get d4u.toNat h4
            let sh4 := P.sharedRow.get d4u.toNat h4
            if (D4 &&& (sh4.get d0u.toNat h0 ||| sh4.get d1u.toNat h1 ||| sh4.get d2u.toNat h2 ||| sh4.get d3u.toNat h3)) != 0 then fail6 st else
            let rns := rdv64 data p5
            if rns == rdvNone then fail6 st else
            stepsS5 P data ⟨d0u.toNat, h0⟩ ⟨d1u.toNat, h1⟩ ⟨d2u.toNat, h2⟩ ⟨d3u.toNat, h3⟩ ⟨d4u.toNat, h4⟩
              D0 D1 D2 D3 D4 (rdvVal rns).toNat (rdvPos rns) st
          else fail6 st
        else fail6 st
      else fail6 st
    else fail6 st
  else fail6 st

/-! ## General proof-indexed streaming P and S loops (for n > 5 or n < 2/3) -/

def checkPLoop {m n : Nat} (P : PreP6 m n) (data : ByteArray) (cnt : Nat) (hcnt : cnt ≤ m)
    (k : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (st : StP6 m) : StP6 m :=
  if hk : k < cnt then
    let r := rdv64 data p
    if r == rdvNone then
      { st with dsBuf := dsBuf, ok := false }
    else
      let du := rdvVal r
      let p' := rdvPos r
      if hd : du.toNat < m then
        if syndBit st.s0 st.s1 st.s2 du then
          let locd := st.loc.get du.toNat hd
          let srow := P.sharedRow.get du.toNat hd
          let hkm : k ≤ m := Nat.le_trans (Nat.le_of_lt hk) hcnt
          if nodupAndPairOK srow locd dsBuf du.toNat k hkm 0 then
            checkPLoop P data cnt hcnt (k + 1) p' (dsBuf.set k ⟨du.toNat, hd⟩ (Nat.lt_of_lt_of_le hk hcnt)) st
          else
            { st with dsBuf := dsBuf, ok := false }
        else
          { st with dsBuf := dsBuf, ok := false }
      else
        { st with dsBuf := dsBuf, ok := false }
  else
    { st with dsBuf := dsBuf, pos := p }
termination_by cnt - k

def checkSSteps {m n : Nat} (P : PreP6 m n) (data : ByteArray) (cnt : Nat) (hcnt : cnt ≤ m)
    (rem : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (domBuf : Vec UInt32 m) (st : StP6 m) : StP6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then
      { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
    else
      let tdu := rdvVal rtd
      let p5 := rdvPos rtd
      if htd : tdu.toNat < m then
        if anyDomZero domBuf cnt hcnt 0 then
          { st with dsBuf := dsBuf, domBuf := domBuf, pos := p5 }
        else
          let crow := P.covRow.get tdu.toNat htd
          let par := scanB32 crow dsBuf domBuf cnt hcnt cnt 0 0
          let ok := par != 2 && (par != (if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0))
          { st with dsBuf := dsBuf, domBuf := domBuf, pos := p5, ok := ok }
      else
        { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then
      { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
    else
      let du := rdvVal r1
      let p1 := rdvPos r1
      let r2 := rdv64 data p1
      if r2 == rdvNone then
        { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
      else
        let iu := rdvVal r2
        let p2 := rdvPos r2
        if hd : du.toNat < m then
          if hi : iu.toNat < cnt then
            let crow := P.covRow.get du.toNat hd
            let par := scanB32 crow dsBuf domBuf cnt hcnt iu.toNat 0 0
            if par == 2 then
              { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
            else
              let him : iu.toNat < m := Nat.lt_of_lt_of_le hi hcnt
              let tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
              let Di := domBuf.get iu.toNat him
              let ei := dsBuf.get iu.toNat him
              let cv := crow.get ei.val ei.isLt &&& Di
              let newD := if tgt != par then cv else Di ^^^ cv
              checkSSteps P data cnt hcnt rem' p2 dsBuf (domBuf.set iu.toNat newD him) st
          else
            { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
        else
          { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }

def checkSReadDs {m n : Nat} (P : PreP6 m n) (data : ByteArray) (cnt : Nat) (hcnt : cnt ≤ m)
    (k : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (domBuf : Vec UInt32 m) (st : StP6 m) : StP6 m :=
  if hk : k < cnt then
    let r := rdv64 data p
    if r == rdvNone then
      { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
    else
      let du := rdvVal r
      let p' := rdvPos r
      if hd : du.toNat < m then
        if syndBit st.s0 st.s1 st.s2 du then
          let locd := st.loc.get du.toNat hd
          let srow := P.sharedRow.get du.toNat hd
          let hkm : k ≤ m := Nat.le_trans (Nat.le_of_lt hk) hcnt
          if nodupAndPairOK srow locd dsBuf du.toNat k hkm 0 then
            let hkl : k < m := Nat.lt_of_lt_of_le hk hcnt
            checkSReadDs P data cnt hcnt (k + 1) p'
              (dsBuf.set k ⟨du.toNat, hd⟩ hkl) (domBuf.set k locd hkl) st
          else
            { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
        else
          { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
      else
        { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
  else
    let rns := rdv64 data p
    if rns == rdvNone then
      { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
    else
      let ns := (rdvVal rns).toNat
      let p3 := rdvPos rns
      checkSSteps P data cnt hcnt ns p3 dsBuf domBuf st
termination_by cnt - k

@[inline] def bump6 {m : Nat} (st : StP6 m) : StP6 m := { st with nodes := st.nodes + 1 }

/-! ## The L1 node -/

section L1P6
variable {m n : Nat} (P : PreP6 m n) (dummyDs : Vec (Fin m) m) (dummyU32 : Vec UInt32 m)
  (W : UInt32) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)

mutual
def nodeP6 (fuel : Nat) (w : UInt32) (st0 : StP6 m) : StP6 m :=
  let st := bump6 st0
  let pos := st.pos
  if hpos : pos.toNat < data.size then
    let t := data[pos.toNat]
    let p1 := pos + 1
    if t == 80 then -- 'P' (66%)
      let r := rdv64 data p1
      if r == rdvNone then fail6 st else
      let cntU := rdvVal r
      let p2 := rdvPos r
      if W - w < cntU then
        if cntU == 5 then checkP5 P data p2 st
        else if cntU == 4 then checkP4 P data p2 st
        else if cntU == 3 then checkP3 P data p2 st
        else if cntU == 2 then checkP2 P data p2 st
        else if hcnt : cntU.toNat ≤ m then
          let dsBuf := st.dsBuf
          let st1 := { st with dsBuf := dummyDs }
          checkPLoop P data cntU.toNat hcnt 0 p2 dsBuf st1
        else fail6 st
      else fail6 st
    else if t == 83 then -- 'S' (22%)
      let r := rdv64 data p1
      if r == rdvNone then fail6 st else
      let cntU := rdvVal r
      let p2 := rdvPos r
      if cntU == W - w && 0 < cntU then
        if cntU == 4 then checkS4 P data p2 st
        else if cntU == 5 then checkS5 P data p2 st
        else if cntU == 3 then checkS3 P data p2 st
        else if hcnt : cntU.toNat ≤ m then
          let dsBuf := st.dsBuf
          let domBuf := st.domBuf
          let st1 := { st with dsBuf := dummyDs, domBuf := dummyU32 }
          checkSReadDs P data cntU.toNat hcnt 0 p2 dsBuf domBuf st1
        else fail6 st
      else fail6 st
    else if t == 66 then -- 'B' (7%)
      let r := rdv64 data p1
      if r == rdvNone then fail6 st else
      let du := rdvVal r
      let p2 := rdvPos r
      if hd : du.toNat < m then
        if syndBit st.s0 st.s1 st.s2 du then
          match fuel with
          | 0 => fail6 st
          | f + 1 =>
            let mask := st.loc.get du.toNat hd
            let tarr := P.touchArr.get du.toNat hd
            let st' := kidsP6 f (w + 1) tarr mask 0 { st with pos := p2 }
            if st'.ok then
              let loc := st'.loc
              let st2 := { st' with loc := dummyU32 }
              { st2 with loc := restoreMaskLoop P tarr mask 0 loc }
            else st'
        else fail6 st
      else fail6 st
    else if t == 87 then -- 'W' (4%)
      if (st.s0 ||| st.s1 ||| st.s2) != 0 && W ≤ w then { st with pos := p1 } else fail6 st
    else if t == 75 then -- 'K' (<1%)
      let r := rdv64 data p1
      if r == rdvNone then fail6 st else
      let du := rdvVal r
      let p2 := rdvPos r
      if hd : du.toNat < m then
        if syndBit st.s0 st.s1 st.s2 du && st.loc.get du.toNat hd == 0 then
          { st with pos := p2 }
        else fail6 st
      else fail6 st
    else if t == 90 then -- 'Z' (<1%)
      if (st.s0 ||| st.s1 ||| st.s2) == 0 && st.logm == 0 then { st with pos := p1 } else fail6 st
    else if t == 69 then -- 'E' (<1%)
      let r := rdv64 data p1
      if r == rdvNone then fail6 st else
      let g := (rdvVal r).toNat
      let p2 := rdvPos r
      if (st.s0 ||| st.s1 ||| st.s2) == 0 && st.logm != 0 && decide (g < G.size) &&
          list.contains (imageSorted (G.getD g #[]) (chosenToList st.chosenBuf w.toNat [])) then { st with pos := p2 }
      else fail6 st
    else fail6 st
  else fail6 st
termination_by (fuel, 0)

def kidsP6 (fuel : Nat) (w : UInt32) (tarr : Array (Fin n)) (mask : UInt32) (k : Nat) (st : StP6 m) : StP6 m :=
  if hk : k < tarr.size then
    if mask == 0 then st
    else if (mask &&& 1) != 0 then
      let c := tarr[k]
      let st' := nodeP6 fuel w (selP6 P (w - 1).toNat c st)
      if st'.ok then kidsP6 fuel w tarr (mask >>> 1) (k + 1) (deselP6 P c st') else st'
    else
      kidsP6 fuel w tarr (mask >>> 1) (k + 1) st
  else st
termination_by (fuel, tarr.size + 1 - k)
end

end L1P6

structure PreWrap (M : Mx) where
  hasP6 : Bool
  fpre : Pre
  p6 : Option (PreP6 M.m M.n)

def mkPreWrap (M : Mx) : PreWrap M :=
  let fp := mkPre M
  if _ : 0 < M.m then
    if _ : 0 < M.n then
      let p6 := mkPreP6 M
      if p6.ok32 then ⟨true, fp, some p6⟩ else ⟨false, fp, none⟩
    else ⟨false, fp, none⟩
  else ⟨false, fp, none⟩

def taskP6Nodes (M : Mx) (pw : PreWrap M) (Wnat : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (s : Snap) (fuel : Nat) : Option Nat :=
  match pw.p6 with
  | none => none
  | some P =>
    if hm : 0 < M.m then
      let zFin : Fin M.m := ⟨0, hm⟩
      let dummyDs : Vec (Fin M.m) M.m := Vec.replicate M.m zFin
      let dummyU32 : Vec UInt32 M.m := Vec.replicate M.m 0
      let loc0 := initLoc M s.avail
      let (s0, s1, s2) := initSynd3 M.m s.synd
      let cbuf0 := initChosenBuf (s.chosen.length + fuel + 1) s.chosen
      let st0 : StP6 M.m := ⟨loc0, cbuf0, Vec.replicate M.m zFin, Vec.replicate M.m 0,
                             s0, s1, s2, s.logm.toUInt64, 0, 0, true⟩
      let st := nodeP6 P dummyDs dummyU32 Wnat.toUInt32 G list data fuel s.chosen.length.toUInt32 st0
      if st.ok && st.pos.toNat == data.size then some st.nodes.toNat else none
    else none

def syndOKAux (synd : ByteArray) : Nat → Nat → Bool
  | 0, acc => acc == 0
  | d + 1, acc =>
    let v := synd.get! d
    if v == 0 then syndOKAux synd d acc
    else if v == 1 then (if 0 < acc then syndOKAux synd d (acc - 1) else false)
    else false

def availOKAux (avail : ByteArray) : Nat → Bool
  | 0 => true
  | c + 1 =>
    let v := avail.get! c
    (v == 0 || v == 1) && availOKAux avail c

def taskP6Checked (M : Mx) (pw : PreWrap M) (Wnat : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (s : Snap) (fuel : Nat) : Option Nat :=
  if pw.hasP6 && data.size < 2147483648 && Wnat < 1024 &&
      M.n < 2147483648 &&
      s.avail.size == M.n && s.synd.size == M.m &&
      s.chosen.length + fuel < 2147483648 &&
      s.logm < 18446744073709551616 &&
      s.chosen.all (fun c => decide (c < 2147483648)) &&
      availOKAux s.avail M.n && syndOKAux s.synd M.m s.odd then
    taskP6Nodes M pw Wnat G list data s fuel
  else
    match ExecF.node1 pw.fpre M Wnat G list data false fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => none
    | some st => if st.pos == data.size then some st.nodes else none

def taskP6 (M : Mx) (pw : PreWrap M) (Wnat : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (s : Snap) (fuel : Nat) : Bool :=
  if pw.hasP6 && data.size < 2147483648 && Wnat < 1024 &&
      M.n < 2147483648 &&
      s.avail.size == M.n && s.synd.size == M.m &&
      s.chosen.length + fuel < 2147483648 &&
      s.logm < 18446744073709551616 &&
      s.chosen.all (fun c => decide (c < 2147483648)) &&
      availOKAux s.avail M.n && syndOKAux s.synd M.m s.odd then
    (taskP6Nodes M pw Wnat G list data s fuel).isSome
  else
    ExecF.task1 pw.fpre M Wnat G list data s fuel

end ExecP6
end TwoLevel
end CDCert
