/-
Code/ExecQP6.lean — Bitmask-refined Code-Fast executable core (proved sound in Code/FastQP6Main.lean).
Pure total safe Lean 4 (zero unsafe/partial/extern/sorry/Id.run/let mut):
 - Reuses proved `TwoLevel.ExecP6` primitives (`rdv64`, `Vec`, `scanB32`, `anyDomZero`,
 `nodupAndPairOK`, `initLoc`, `initChosenBuf`, `chosenToList`, `chk1`, `filt1`, `availOKAux`, `syndOKAux`).
 - Hardened `mkPreQ6`/`mkPreQ6Wrap` (returns `none` when `!ok32`, checks `maxTouchLen ≤ 32`,
 `memOK` for every column, `M.m < 65536`, `M.n < 2^31`).
 - Guarded `taskQ6Checked` (`Option Nat`) and `taskQ6` (`Bool`) with full runtime guards and
 fallback to proved `Code.ExecQF.task1q`.
-/
import Code.ExecQFast
import TwoLevel.ExecFastP6

namespace CDCert
namespace Code
namespace ExecQP6
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF CDCert.TwoLevel.ExecP6 CDCert.Code.Exec

/-! ## Packed scalar ColInfoQ & PreQ6 -/

@[inline] def noSib : UInt32 := 0xFFFFFFFF

structure ColInfoQ where
  start : Nat
  stop : Nat
  s1 : UInt32
  s2 : UInt32

structure PreQ6 (m n : Nat) where
  ok32 : Bool
  covRow : Vec (Vec UInt32 m) m
  sharedRow : Vec (Vec UInt32 m) m
  touchArr : Vec (Array (Fin n)) m
  csrLen : Nat
  colDet : Vec (Fin m) csrLen
  colBit : Vec UInt32 csrLen
  colInfo : Vec ColInfoQ n
  hcolStop : ∀ (c : Fin n), (colInfo.get c.val c.isLt).stop ≤ csrLen
  fpre : Pre

def addTouchBitsQ {m : Nat} (n : Nat) (d : Fin m) :
    List Nat → UInt32 → Array (List (Fin m × UInt32)) → Array (List (Fin m × UInt32))
  | [], _, acc => acc
  | c :: cs, bit, acc =>
    let acc' := if c < n then acc.modify c (fun l => (d, bit) :: l) else acc
    addTouchBitsQ n d cs (bit <<< 1) acc'

def buildColListsQ (M : Mx) : Nat → Array (List (Fin M.m × UInt32)) → Array (List (Fin M.m × UInt32))
  | 0, acc => acc
  | d + 1, acc =>
    let acc' :=
      if hd : d < M.m then addTouchBitsQ M.n ⟨d, hd⟩ (M.touch.getD d []) 1 acc
      else acc
    buildColListsQ M d acc'

def appendColEntriesQ {m : Nat} : List (Fin m × UInt32) →
    Array (Fin m) → Array UInt32 → Array (Fin m) × Array UInt32
  | [], det, bits => (det, bits)
  | (df, b) :: rest, det, bits => appendColEntriesQ rest (det.push df) (bits.push b)

def buildCSRRecQ (M : Mx) (grp : Array Nat) (mem : Array (List Nat))
    (cols : Array (List (Fin M.m × UInt32))) (c : Nat)
    (det : Array (Fin M.m)) (bits : Array UInt32) (infos : Array ColInfoQ) :
    Array (Fin M.m) × Array UInt32 × Array ColInfoQ :=
  if _ : c < M.n then
    let start := det.size
    let (det', bits') := appendColEntriesQ (cols.getD c []) det bits
    let stop := det'.size
    let ms := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c)
    let (s1, s2) := match ms with
      | [] => (noSib, noSib)
      | [a] => (a.toUInt32, noSib)
      | a :: b :: _ => (a.toUInt32, b.toUInt32)
    let infos' := infos.push ⟨start, stop, s1, s2⟩
    buildCSRRecQ M grp mem cols (c + 1) det' bits' infos'
  else (det, bits, infos)
termination_by M.n - c

def mkPreQ6 (M : Mx) (grp : Array Nat) (mem : Array (List Nat)) : PreQ6 M.m M.n :=
  let fp := mkPre M
  let memOK := (List.range M.n).all (fun c =>
    let ms := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c)
    ms.length ≤ 2 && nodupN ms && ms.all (fun c' => decide (c' < M.n)))
  let ok32 := maxTouchLen M.touch ≤ 32 && memOK && M.m < 65536 && M.n < 2147483648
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
  let cols := buildColListsQ M M.m (Array.replicate M.n [])
  let (detArr, bitArr, infoArr) := buildCSRRecQ M grp mem cols 0 #[] #[] (Array.emptyWithCapacity M.n)
  let csrLen := min detArr.size bitArr.size
  let colDet : Vec (Fin M.m) csrLen := Vec.ofFn fun i =>
    detArr[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))
  let colBit : Vec UInt32 csrLen := Vec.ofFn fun i =>
    bitArr[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))
  let colInfo : Vec ColInfoQ M.n := Vec.ofFn fun c =>
    if hc : c.val < infoArr.size then
      let ci := infoArr[c.val]
      ⟨min ci.start csrLen, min ci.stop csrLen, ci.s1, ci.s2⟩
    else ⟨0, 0, noSib, noSib⟩
  let hcolStop : ∀ (c : Fin M.n), (colInfo.get c.val c.isLt).stop ≤ csrLen := by
    intro c
    simp only [colInfo, Vec.get, Vec.ofFn, Array.getElem_ofFn]
    split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _
  ⟨ok32, covRow, sharedRow, touchArr, csrLen, colDet, colBit, colInfo, hcolStop, fp⟩

/-! ## State (reused in-place) -/

structure StQ6 (m : Nat) where
  avail : ByteArray
  synd : ByteArray
  loc : Vec UInt32 m
  chosenBuf : Array UInt32
  dsBuf : Vec (Fin m) m
  domBuf : Vec UInt32 m
  odd : UInt32
  pos : UInt32
  nodes : UInt64
  ok : Bool

def chosenRangeLogm (M : Mx) (buf : Array UInt32) (w0 : UInt32) (i : UInt32) (b : Nat) : Nat :=
  if h : w0 < i then
    let i' := i - 1
    let c := (buf.getD i'.toNat 0).toNat
    chosenRangeLogm M buf w0 i' (b ^^^ M.lab.getD c 0)
  else b
termination_by i.toNat
decreasing_by all_goals (have hlt : w0.toNat < i.toNat := h; simp only [UInt32.toNat_sub, UInt32.toNat_one]; omega)

/-! ## Proof-indexed CSR sel / desel / restore loops -/

def clearColCSRQ {m n : Nat} (P : PreQ6 m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen) (loc : Vec UInt32 m) : Vec UInt32 m :=
  if h : idx < stop then
    let hi : idx < P.csrLen := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    let old := loc.get d.val d.isLt
    clearColCSRQ P (idx + 1) stop hstop (loc.set d.val (old &&& (~~~bit)) d.isLt)
  else loc
termination_by stop - idx

def restoreColCSRQ {m n : Nat} (P : PreQ6 m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen) (loc : Vec UInt32 m) : Vec UInt32 m :=
  if h : idx < stop then
    let hi : idx < P.csrLen := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    let old := loc.get d.val d.isLt
    restoreColCSRQ P (idx + 1) stop hstop (loc.set d.val (old ||| bit) d.isLt)
  else loc
termination_by stop - idx

def selCSR {m n : Nat} (P : PreQ6 m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen)
    (synd : ByteArray) (loc : Vec UInt32 m) (odd : UInt32) (st : StQ6 m) : StQ6 m :=
  if h : idx < stop then
    let hi : idx < P.csrLen := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let bit := P.colBit.get idx hi
    let v := synd.get! d.val
    let synd' := synd.set! d.val (1 - v)
    let odd' := if v == 0 then odd + 1 else odd - 1
    let old := loc.get d.val d.isLt
    selCSR P (idx + 1) stop hstop synd' (loc.set d.val (old &&& (~~~bit)) d.isLt) odd' st
  else
    { st with synd := synd, loc := loc, odd := odd }
termination_by stop - idx

def deselCSR {m n : Nat} (P : PreQ6 m n) (idx stop : Nat) (hstop : stop ≤ P.csrLen)
    (synd : ByteArray) (odd : UInt32) (st : StQ6 m) : StQ6 m :=
  if h : idx < stop then
    let hi : idx < P.csrLen := Nat.lt_of_lt_of_le h hstop
    let d := P.colDet.get idx hi
    let v := synd.get! d.val
    let synd' := synd.set! d.val (1 - v)
    let odd' := if v == 0 then odd + 1 else odd - 1
    deselCSR P (idx + 1) stop hstop synd' odd' st
  else
    { st with synd := synd, odd := odd }
termination_by stop - idx

def selQ6 {m n : Nat} (P : PreQ6 m n) (dummyU32 : Vec UInt32 m) (w : Nat) (c : Fin n)
    (h1 : Bool) (s1 : UInt32) (h2 : Bool) (s2 : UInt32) (st : StQ6 m) : StQ6 m :=
  let info := P.colInfo.get c.val c.isLt
  match st with
  | ⟨avail, synd, loc, cbuf, dsBuf, domBuf, odd, pos, nodes, ok⟩ =>
    let avail1 := avail.set! c.val 0
    let avail2 := if h1 then avail1.set! s1.toNat 0 else avail1
    let avail3 := if h2 then avail2.set! s2.toNat 0 else avail2
    let loc1 := if h1 then
      if hs1 : s1.toNat < n then
        let i1 := P.colInfo.get s1.toNat hs1
        clearColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) loc
      else loc
    else loc
    let loc2 := if h2 then
      if hs2 : s2.toNat < n then
        let i2 := P.colInfo.get s2.toNat hs2
        clearColCSRQ P i2.start i2.stop (P.hcolStop ⟨s2.toNat, hs2⟩) loc1
      else loc1
    else loc1
    let st' : StQ6 m := ⟨avail3, ByteArray.empty, dummyU32, cbuf.set! w c.val.toUInt32, dsBuf, domBuf, odd, pos, nodes, ok⟩
    selCSR P info.start info.stop (P.hcolStop c) synd loc2 odd st'

def deselQ6 {m n : Nat} (P : PreQ6 m n) (c : Fin n)
    (h1 : Bool) (s1 : UInt32) (h2 : Bool) (s2 : UInt32) (st : StQ6 m) : StQ6 m :=
  let info := P.colInfo.get c.val c.isLt
  match st with
  | ⟨avail, synd, loc, cbuf, dsBuf, domBuf, odd, pos, nodes, ok⟩ =>
    let avail1 := if h1 then avail.set! s1.toNat 1 else avail
    let avail2 := if h2 then avail1.set! s2.toNat 1 else avail1
    let loc1 := if h1 then
      if hs1 : s1.toNat < n then
        let i1 := P.colInfo.get s1.toNat hs1
        restoreColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) loc
      else loc
    else loc
    let loc2 := if h2 then
      if hs2 : s2.toNat < n then
        let i2 := P.colInfo.get s2.toNat hs2
        restoreColCSRQ P i2.start i2.stop (P.hcolStop ⟨s2.toNat, hs2⟩) loc1
      else loc1
    else loc1
    let st' : StQ6 m := ⟨avail2, ByteArray.empty, loc2, cbuf, dsBuf, domBuf, odd, pos, nodes, ok⟩
    deselCSR P info.start info.stop (P.hcolStop c) synd odd st'

def restoreMaskLoopQ {m n : Nat} (P : PreQ6 m n) (tarr : Array (Fin n)) (mask : UInt32) (k : Nat)
    (avail : ByteArray) (loc : Vec UInt32 m) (st : StQ6 m) : StQ6 m :=
  if hk : k < tarr.size then
    if mask == 0 then { st with avail := avail, loc := loc }
    else if (mask &&& 1) != 0 then
      let c := tarr[k]
      let info := P.colInfo.get c.val c.isLt
      restoreMaskLoopQ P tarr (mask >>> 1) (k + 1) (avail.set! c.val 1) (restoreColCSRQ P info.start info.stop (P.hcolStop c) loc) st
    else
      restoreMaskLoopQ P tarr (mask >>> 1) (k + 1) avail loc st
  else { st with avail := avail, loc := loc }
termination_by tarr.size - k

/-! ## Register-only fast paths for P2..P5 and S3..S5 -/

@[inline] def failQ6 {m : Nat} (st : StQ6 m) : StQ6 m := { st with ok := false }
@[inline] def bumpQ6 {m : Nat} (st : StQ6 m) : StQ6 m := { st with nodes := st.nodes + 1 }

def checkP2Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) == 0 then { st with pos := p2 } else failQ6 st
    else failQ6 st
  else failQ6 st

def checkP3Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) != 0 then failQ6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then failQ6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if st.synd.get! d2u.toNat != 1 || d2u == d0u || d2u == d1u then failQ6 st else
        let loc2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (loc2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) == 0 then { st with pos := p3 } else failQ6 st
      else failQ6 st
    else failQ6 st
  else failQ6 st

def checkP4Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) != 0 then failQ6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then failQ6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if st.synd.get! d2u.toNat != 1 || d2u == d0u || d2u == d1u then failQ6 st else
        let loc2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (loc2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then failQ6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then failQ6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if st.synd.get! d3u.toNat != 1 || d3u == d0u || d3u == d1u || d3u == d2u then failQ6 st else
          let loc3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (loc3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) == 0 then
            { st with pos := p4 }
          else failQ6 st
        else failQ6 st
      else failQ6 st
    else failQ6 st
  else failQ6 st

def checkP5Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let loc1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (loc1 &&& sh1.get d0u.toNat h0) != 0 then failQ6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then failQ6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if st.synd.get! d2u.toNat != 1 || d2u == d0u || d2u == d1u then failQ6 st else
        let loc2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (loc2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then failQ6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then failQ6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if st.synd.get! d3u.toNat != 1 || d3u == d0u || d3u == d1u || d3u == d2u then failQ6 st else
          let loc3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (loc3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) != 0 then failQ6 st else
          let r4 := rdv64 data p4
          if r4 == rdvNone then failQ6 st else
          let d4u := rdvVal r4; let p5 := rdvPos r4
          if h4 : d4u.toNat < m then
            if st.synd.get! d4u.toNat != 1 || d4u == d0u || d4u == d1u || d4u == d2u || d4u == d3u then failQ6 st else
            let loc4 := st.loc.get d4u.toNat h4
            let sh4 := P.sharedRow.get d4u.toNat h4
            if (loc4 &&& (sh4.get d0u.toNat h0 ||| sh4.get d1u.toNat h1 ||| sh4.get d2u.toNat h2 ||| sh4.get d3u.toNat h3)) == 0 then
              { st with pos := p5 }
            else failQ6 st
          else failQ6 st
        else failQ6 st
      else failQ6 st
    else failQ6 st
  else failQ6 st

def stepsS3Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (d0 d1 d2 : Fin m)
    (D0 D1 D2 : UInt32) (rem : Nat) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then failQ6 st else
    let tdu := rdvVal rtd; let p5 := rdvPos rtd
    if htd : tdu.toNat < m then
      if D0 == 0 || D1 == 0 || D2 == 0 then { st with pos := p5 } else
      let cr := P.covRow.get tdu.toNat htd
      let par0 := chk1 (cr.get d0.val d0.isLt) D0 0
      if par0 == 2 then failQ6 st else
      let par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
      if par1 == 2 then failQ6 st else
      let par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
      if par2 != 2 && par2 != (if st.synd.get! tdu.toNat == 1 then 1 else 0) then { st with pos := p5 } else failQ6 st
    else failQ6 st
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then failQ6 st else
    let du := rdvVal r1; let p1 := rdvPos r1
    let r2 := rdv64 data p1
    if r2 == rdvNone then failQ6 st else
    let iu := rdvVal r2; let p2 := rdvPos r2
    if hd : du.toNat < m then
      let cr := P.covRow.get du.toNat hd
      let tgt : UInt8 := if st.synd.get! du.toNat == 1 then 1 else 0
      if iu == 0 then
        let par := chk1 (cr.get d1.val d1.isLt) D1 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        stepsS3Q P data d0 d1 d2 (filt1 (cr.get d0.val d0.isLt) D0 tgt par) D1 D2 rem' p2 st
      else if iu == 1 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        stepsS3Q P data d0 d1 d2 D0 (filt1 (cr.get d1.val d1.isLt) D1 tgt par) D2 rem' p2 st
      else if iu == 2 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then failQ6 st else
        stepsS3Q P data d0 d1 d2 D0 D1 (filt1 (cr.get d2.val d2.isLt) D2 tgt par) rem' p2 st
      else failQ6 st
    else failQ6 st

def checkS3Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let D0 := st.loc.get d0u.toNat h0
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let D1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (D1 &&& sh1.get d0u.toNat h0) != 0 then failQ6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then failQ6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if st.synd.get! d2u.toNat != 1 || d2u == d0u || d2u == d1u then failQ6 st else
        let D2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (D2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then failQ6 st else
        let rns := rdv64 data p3
        if rns == rdvNone then failQ6 st else
        stepsS3Q P data ⟨d0u.toNat, h0⟩ ⟨d1u.toNat, h1⟩ ⟨d2u.toNat, h2⟩ D0 D1 D2 (rdvVal rns).toNat (rdvPos rns) st
      else failQ6 st
    else failQ6 st
  else failQ6 st

def stepsS4Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (d0 d1 d2 d3 : Fin m)
    (D0 D1 D2 D3 : UInt32) (rem : Nat) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then failQ6 st else
    let tdu := rdvVal rtd; let p5 := rdvPos rtd
    if htd : tdu.toNat < m then
      if D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 then { st with pos := p5 } else
      let cr := P.covRow.get tdu.toNat htd
      let par := chk1 (cr.get d0.val d0.isLt) D0 0
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d1.val d1.isLt) D1 par
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d2.val d2.isLt) D2 par
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d3.val d3.isLt) D3 par
      if par != 2 && par != (if st.synd.get! tdu.toNat == 1 then 1 else 0) then { st with pos := p5 } else failQ6 st
    else failQ6 st
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then failQ6 st else
    let du := rdvVal r1; let p1 := rdvPos r1
    let r2 := rdv64 data p1
    if r2 == rdvNone then failQ6 st else
    let iu := rdvVal r2; let p2 := rdvPos r2
    if hd : du.toNat < m then
      let cr := P.covRow.get du.toNat hd
      let tgt : UInt8 := if st.synd.get! du.toNat == 1 then 1 else 0
      if iu == 0 then
        let par := chk1 (cr.get d1.val d1.isLt) D1 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        stepsS4Q P data d0 d1 d2 d3 (filt1 (cr.get d0.val d0.isLt) D0 tgt par) D1 D2 D3 rem' p2 st
      else if iu == 1 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        stepsS4Q P data d0 d1 d2 d3 D0 (filt1 (cr.get d1.val d1.isLt) D1 tgt par) D2 D3 rem' p2 st
      else if iu == 2 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        stepsS4Q P data d0 d1 d2 d3 D0 D1 (filt1 (cr.get d2.val d2.isLt) D2 tgt par) D3 rem' p2 st
      else if iu == 3 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        stepsS4Q P data d0 d1 d2 d3 D0 D1 D2 (filt1 (cr.get d3.val d3.isLt) D3 tgt par) rem' p2 st
      else failQ6 st
    else failQ6 st

def checkS4Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let D0 := st.loc.get d0u.toNat h0
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let D1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (D1 &&& sh1.get d0u.toNat h0) != 0 then failQ6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then failQ6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if st.synd.get! d2u.toNat != 1 || d2u == d0u || d2u == d1u then failQ6 st else
        let D2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (D2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then failQ6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then failQ6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if st.synd.get! d3u.toNat != 1 || d3u == d0u || d3u == d1u || d3u == d2u then failQ6 st else
          let D3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (D3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) != 0 then failQ6 st else
          let rns := rdv64 data p4
          if rns == rdvNone then failQ6 st else
          stepsS4Q P data ⟨d0u.toNat, h0⟩ ⟨d1u.toNat, h1⟩ ⟨d2u.toNat, h2⟩ ⟨d3u.toNat, h3⟩
            D0 D1 D2 D3 (rdvVal rns).toNat (rdvPos rns) st
        else failQ6 st
      else failQ6 st
    else failQ6 st
  else failQ6 st

def stepsS5Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (d0 d1 d2 d3 d4 : Fin m)
    (D0 D1 D2 D3 D4 : UInt32) (rem : Nat) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then failQ6 st else
    let tdu := rdvVal rtd; let p5 := rdvPos rtd
    if htd : tdu.toNat < m then
      if D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 || D4 == 0 then { st with pos := p5 } else
      let cr := P.covRow.get tdu.toNat htd
      let par := chk1 (cr.get d0.val d0.isLt) D0 0
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d1.val d1.isLt) D1 par
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d2.val d2.isLt) D2 par
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d3.val d3.isLt) D3 par
      if par == 2 then failQ6 st else
      let par := chk1 (cr.get d4.val d4.isLt) D4 par
      if par != 2 && par != (if st.synd.get! tdu.toNat == 1 then 1 else 0) then { st with pos := p5 } else failQ6 st
    else failQ6 st
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then failQ6 st else
    let du := rdvVal r1; let p1 := rdvPos r1
    let r2 := rdv64 data p1
    if r2 == rdvNone then failQ6 st else
    let iu := rdvVal r2; let p2 := rdvPos r2
    if hd : du.toNat < m then
      let cr := P.covRow.get du.toNat hd
      let tgt : UInt8 := if st.synd.get! du.toNat == 1 then 1 else 0
      if iu == 0 then
        let par := chk1 (cr.get d1.val d1.isLt) D1 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then failQ6 st else
        stepsS5Q P data d0 d1 d2 d3 d4 (filt1 (cr.get d0.val d0.isLt) D0 tgt par) D1 D2 D3 D4 rem' p2 st
      else if iu == 1 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then failQ6 st else
        stepsS5Q P data d0 d1 d2 d3 d4 D0 (filt1 (cr.get d1.val d1.isLt) D1 tgt par) D2 D3 D4 rem' p2 st
      else if iu == 2 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then failQ6 st else
        stepsS5Q P data d0 d1 d2 d3 d4 D0 D1 (filt1 (cr.get d2.val d2.isLt) D2 tgt par) D3 D4 rem' p2 st
      else if iu == 3 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d4.val d4.isLt) D4 par
        if par == 2 then failQ6 st else
        stepsS5Q P data d0 d1 d2 d3 d4 D0 D1 D2 (filt1 (cr.get d3.val d3.isLt) D3 tgt par) D4 rem' p2 st
      else if iu == 4 then
        let par := chk1 (cr.get d0.val d0.isLt) D0 0
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d1.val d1.isLt) D1 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d2.val d2.isLt) D2 par
        if par == 2 then failQ6 st else
        let par := chk1 (cr.get d3.val d3.isLt) D3 par
        if par == 2 then failQ6 st else
        stepsS5Q P data d0 d1 d2 d3 d4 D0 D1 D2 D3 (filt1 (cr.get d4.val d4.isLt) D4 tgt par) rem' p2 st
      else failQ6 st
    else failQ6 st

def checkS5Q {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (p : UInt32) (st : StQ6 m) : StQ6 m :=
  let r0 := rdv64 data p
  if r0 == rdvNone then failQ6 st else
  let d0u := rdvVal r0; let p1 := rdvPos r0
  if h0 : d0u.toNat < m then
    if st.synd.get! d0u.toNat != 1 then failQ6 st else
    let D0 := st.loc.get d0u.toNat h0
    let r1 := rdv64 data p1
    if r1 == rdvNone then failQ6 st else
    let d1u := rdvVal r1; let p2 := rdvPos r1
    if h1 : d1u.toNat < m then
      if st.synd.get! d1u.toNat != 1 || d1u == d0u then failQ6 st else
      let D1 := st.loc.get d1u.toNat h1
      let sh1 := P.sharedRow.get d1u.toNat h1
      if (D1 &&& sh1.get d0u.toNat h0) != 0 then failQ6 st else
      let r2 := rdv64 data p2
      if r2 == rdvNone then failQ6 st else
      let d2u := rdvVal r2; let p3 := rdvPos r2
      if h2 : d2u.toNat < m then
        if st.synd.get! d2u.toNat != 1 || d2u == d0u || d2u == d1u then failQ6 st else
        let D2 := st.loc.get d2u.toNat h2
        let sh2 := P.sharedRow.get d2u.toNat h2
        if (D2 &&& (sh2.get d0u.toNat h0 ||| sh2.get d1u.toNat h1)) != 0 then failQ6 st else
        let r3 := rdv64 data p3
        if r3 == rdvNone then failQ6 st else
        let d3u := rdvVal r3; let p4 := rdvPos r3
        if h3 : d3u.toNat < m then
          if st.synd.get! d3u.toNat != 1 || d3u == d0u || d3u == d1u || d3u == d2u then failQ6 st else
          let D3 := st.loc.get d3u.toNat h3
          let sh3 := P.sharedRow.get d3u.toNat h3
          if (D3 &&& (sh3.get d0u.toNat h0 ||| sh3.get d1u.toNat h1 ||| sh3.get d2u.toNat h2)) != 0 then failQ6 st else
          let r4 := rdv64 data p4
          if r4 == rdvNone then failQ6 st else
          let d4u := rdvVal r4; let p5 := rdvPos r4
          if h4 : d4u.toNat < m then
            if st.synd.get! d4u.toNat != 1 || d4u == d0u || d4u == d1u || d4u == d2u || d4u == d3u then failQ6 st else
            let D4 := st.loc.get d4u.toNat h4
            let sh4 := P.sharedRow.get d4u.toNat h4
            if (D4 &&& (sh4.get d0u.toNat h0 ||| sh4.get d1u.toNat h1 ||| sh4.get d2u.toNat h2 ||| sh4.get d3u.toNat h3)) != 0 then failQ6 st else
            let rns := rdv64 data p5
            if rns == rdvNone then failQ6 st else
            stepsS5Q P data ⟨d0u.toNat, h0⟩ ⟨d1u.toNat, h1⟩ ⟨d2u.toNat, h2⟩ ⟨d3u.toNat, h3⟩ ⟨d4u.toNat, h4⟩
              D0 D1 D2 D3 D4 (rdvVal rns).toNat (rdvPos rns) st
          else failQ6 st
        else failQ6 st
      else failQ6 st
    else failQ6 st
  else failQ6 st

/-! ## General proof-indexed streaming P and S loops -/

def checkPLoopQ {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (cnt : Nat) (hcnt : cnt ≤ m)
    (k : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (st : StQ6 m) : StQ6 m :=
  if hk : k < cnt then
    let r := rdv64 data p
    if r == rdvNone then
      { st with dsBuf := dsBuf, ok := false }
    else
      let du := rdvVal r
      let p' := rdvPos r
      if hd : du.toNat < m then
        if st.synd.get! du.toNat == 1 then
          let locd := st.loc.get du.toNat hd
          let srow := P.sharedRow.get du.toNat hd
          let hkm : k ≤ m := Nat.le_trans (Nat.le_of_lt hk) hcnt
          if nodupAndPairOK srow locd dsBuf du.toNat k hkm 0 then
            checkPLoopQ P data cnt hcnt (k + 1) p' (dsBuf.set k ⟨du.toNat, hd⟩ (Nat.lt_of_lt_of_le hk hcnt)) st
          else
            { st with dsBuf := dsBuf, ok := false }
        else
          { st with dsBuf := dsBuf, ok := false }
      else
        { st with dsBuf := dsBuf, ok := false }
  else
    { st with dsBuf := dsBuf, pos := p }
termination_by cnt - k

def checkSStepsQ {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (cnt : Nat) (hcnt : cnt ≤ m)
    (rem : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (domBuf : Vec UInt32 m) (st : StQ6 m) : StQ6 m :=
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
          let ok := par != 2 && (par != (if st.synd.get! tdu.toNat == 1 then 1 else 0))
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
              let tgt : UInt8 := if st.synd.get! du.toNat == 1 then 1 else 0
              let Di := domBuf.get iu.toNat him
              let ei := dsBuf.get iu.toNat him
              let cv := crow.get ei.val ei.isLt &&& Di
              let newD := if tgt != par then cv else Di ^^^ cv
              checkSStepsQ P data cnt hcnt rem' p2 dsBuf (domBuf.set iu.toNat newD him) st
          else
            { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
        else
          { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }

def checkSReadDsQ {m n : Nat} (P : PreQ6 m n) (data : ByteArray) (cnt : Nat) (hcnt : cnt ≤ m)
    (k : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (domBuf : Vec UInt32 m) (st : StQ6 m) : StQ6 m :=
  if hk : k < cnt then
    let r := rdv64 data p
    if r == rdvNone then
      { st with dsBuf := dsBuf, domBuf := domBuf, ok := false }
    else
      let du := rdvVal r
      let p' := rdvPos r
      if hd : du.toNat < m then
        if st.synd.get! du.toNat == 1 then
          let locd := st.loc.get du.toNat hd
          let srow := P.sharedRow.get du.toNat hd
          let hkm : k ≤ m := Nat.le_trans (Nat.le_of_lt hk) hcnt
          if nodupAndPairOK srow locd dsBuf du.toNat k hkm 0 then
            let hkl : k < m := Nat.lt_of_lt_of_le hk hcnt
            checkSReadDsQ P data cnt hcnt (k + 1) p'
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
      checkSStepsQ P data cnt hcnt ns p3 dsBuf domBuf st
termination_by cnt - k

/-! ## The L1q node -/

section L1Q6
variable {m n : Nat} (P : PreQ6 m n) (M : Mx) (dummyDs : Vec (Fin m) m) (dummyU32 : Vec UInt32 m)
  (W : UInt32) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (b0 : Nat) (w0 : UInt32)

mutual
def nodeQ6 (fuel : Nat) (w : UInt32) (st0 : StQ6 m) : StQ6 m :=
  let st := bumpQ6 st0
  let pos := st.pos
  if hpos : pos.toNat < data.size then
    let t := data[pos.toNat]
    let p1 := pos + 1
    if t == 80 then -- 'P'
      let r := rdv64 data p1
      if r == rdvNone then failQ6 st else
      let cntU := rdvVal r
      let p2 := rdvPos r
      if W - w < cntU then
        if cntU == 5 then checkP5Q P data p2 st
        else if cntU == 4 then checkP4Q P data p2 st
        else if cntU == 3 then checkP3Q P data p2 st
        else if cntU == 2 then checkP2Q P data p2 st
        else if hcnt : cntU.toNat ≤ m then
          let dsBuf := st.dsBuf
          let st1 := { st with dsBuf := dummyDs }
          checkPLoopQ P data cntU.toNat hcnt 0 p2 dsBuf st1
        else failQ6 st
      else failQ6 st
    else if t == 83 then -- 'S'
      let r := rdv64 data p1
      if r == rdvNone then failQ6 st else
      let cntU := rdvVal r
      let p2 := rdvPos r
      if cntU == W - w && 0 < cntU then
        if cntU == 4 then checkS4Q P data p2 st
        else if cntU == 5 then checkS5Q P data p2 st
        else if cntU == 3 then checkS3Q P data p2 st
        else if hcnt : cntU.toNat ≤ m then
          let dsBuf := st.dsBuf
          let domBuf := st.domBuf
          let st1 := { st with dsBuf := dummyDs, domBuf := dummyU32 }
          checkSReadDsQ P data cntU.toNat hcnt 0 p2 dsBuf domBuf st1
        else failQ6 st
      else failQ6 st
    else if t == 66 then -- 'B'
      let r := rdv64 data p1
      if r == rdvNone then failQ6 st else
      let du := rdvVal r
      let p2 := rdvPos r
      if hd : du.toNat < m then
        if st.synd.get! du.toNat == 1 then
          match fuel with
          | 0 => failQ6 st
          | f + 1 =>
            let mask := st.loc.get du.toNat hd
            let tarr := P.touchArr.get du.toNat hd
            let st' := kidsQ6 f (w + 1) tarr mask 0 { st with pos := p2 }
            if st'.ok then
              let avail := st'.avail
              let loc := st'.loc
              let st2 := { st' with avail := ByteArray.empty, loc := dummyU32 }
              restoreMaskLoopQ P tarr mask 0 avail loc st2
            else st'
        else failQ6 st
      else failQ6 st
    else if t == 87 then -- 'W'
      if 0 < st.odd && W ≤ w then { st with pos := p1 } else failQ6 st
    else if t == 75 then -- 'K'
      let r := rdv64 data p1
      if r == rdvNone then failQ6 st else
      let du := rdvVal r
      let p2 := rdvPos r
      if hd : du.toNat < m then
        if st.synd.get! du.toNat == 1 && st.loc.get du.toNat hd == 0 then
          { st with pos := p2 }
        else failQ6 st
      else failQ6 st
    else if t == 90 then -- 'Z'
      if st.odd == 0 && chosenRangeLogm M st.chosenBuf w0 w b0 == 0 then { st with pos := p1 } else failQ6 st
    else if t == 69 then -- 'E'
      let r := rdv64 data p1
      if r == rdvNone then failQ6 st else
      let g := (rdvVal r).toNat
      let p2 := rdvPos r
      if st.odd == 0 && chosenRangeLogm M st.chosenBuf w0 w b0 != 0 && decide (g < G.size) &&
          list.contains (imageSorted (G.getD g #[]) (chosenToList st.chosenBuf w.toNat [])) then { st with pos := p2 }
      else failQ6 st
    else failQ6 st
  else failQ6 st
termination_by (fuel, 0)

def kidsQ6 (fuel : Nat) (w : UInt32) (tarr : Array (Fin n)) (mask : UInt32) (k : Nat) (st : StQ6 m) : StQ6 m :=
  if hk : k < tarr.size then
    if mask == 0 then st
    else if (mask &&& 1) != 0 then
      let c := tarr[k]
      let info := P.colInfo.get c.val c.isLt
      let s1 := info.s1
      let s2 := info.s2
      let h1 := s1 != noSib && st.avail.get! s1.toNat == 1
      let h2 := s2 != noSib && st.avail.get! s2.toNat == 1
      let st' := nodeQ6 fuel w (selQ6 P dummyU32 (w - 1).toNat c h1 s1 h2 s2 st)
      if st'.ok then kidsQ6 fuel w tarr (mask >>> 1) (k + 1) (deselQ6 P c h1 s1 h2 s2 st') else st'
    else
      kidsQ6 fuel w tarr (mask >>> 1) (k + 1) st
  else st
termination_by (fuel, tarr.size + 1 - k)
end

end L1Q6

structure PreQ6Wrap (M : Mx) where
  hasQ6 : Bool
  fpre : Pre
  p6 : Option (PreQ6 M.m M.n)

def mkPreQ6Wrap (M : Mx) (grp : Array Nat) (mem : Array (List Nat)) : PreQ6Wrap M :=
  let fp := mkPre M
  if _ : 0 < M.m then
    if _ : 0 < M.n then
      let p6 := mkPreQ6 M grp mem
      if p6.ok32 then ⟨true, fp, some p6⟩ else ⟨false, fp, none⟩
    else ⟨false, fp, none⟩
  else ⟨false, fp, none⟩

def taskQ6Nodes (M : Mx) (pw : PreQ6Wrap M) (Wnat : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (s : Snap) (fuel : Nat) : Option Nat :=
  match pw.p6 with
  | none => none
  | some P =>
    if hm : 0 < M.m then
      let zFin : Fin M.m := ⟨0, hm⟩
      let dummyDs : Vec (Fin M.m) M.m := Vec.replicate M.m zFin
      let dummyU32 : Vec UInt32 M.m := Vec.replicate M.m 0
      let loc0 := initLoc M s.avail
      let w0 := s.chosen.length.toUInt32
      let cbuf0 := initChosenBuf (s.chosen.length + fuel + 1) s.chosen
      let st0 : StQ6 M.m := ⟨s.avail, s.synd, loc0, cbuf0, Vec.replicate M.m zFin, Vec.replicate M.m 0,
                             s.odd.toUInt32, 0, 0, true⟩
      let st := nodeQ6 P M dummyDs dummyU32 Wnat.toUInt32 G list data s.logm w0 fuel w0 st0
      if st.ok && st.pos.toNat == data.size then some st.nodes.toNat else none
    else none

def taskQ6Checked (M : Mx) (pw : PreQ6Wrap M) (Wnat : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat) : Option Nat :=
  if pw.hasQ6 && data.size < 2147483648 && Wnat < 1024 &&
      M.n < 2147483648 &&
      s.avail.size == M.n && s.synd.size == M.m &&
      s.chosen.length + fuel < 2147483648 &&
      s.chosen.all (fun c => decide (c < 2147483648)) &&
      availOKAux s.avail M.n && syndOKAux s.synd M.m s.odd then
    taskQ6Nodes M pw Wnat G list data s fuel
  else
    match ExecQF.node1q pw.fpre M Wnat G list data false grp mem s.logm s.chosen.length fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => none
    | some st => if st.pos == data.size then some st.nodes else none

def taskQ6 (M : Mx) (pw : PreQ6Wrap M) (Wnat : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat) : Bool :=
  if pw.hasQ6 && data.size < 2147483648 && Wnat < 1024 &&
      M.n < 2147483648 &&
      s.avail.size == M.n && s.synd.size == M.m &&
      s.chosen.length + fuel < 2147483648 &&
      s.chosen.all (fun c => decide (c < 2147483648)) &&
      availOKAux s.avail M.n && syndOKAux s.synd M.m s.odd then
    (taskQ6Nodes M pw Wnat G list data s fuel).isSome
  else
    ExecQF.task1q pw.fpre M Wnat G list data grp mem s fuel

end ExecQP6
end Code
end CDCert
