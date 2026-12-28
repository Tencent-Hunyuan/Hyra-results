/-
TwoLevel/ExecFastP2.lean — Bitmask-refined intermediate core (proved sound in TwoLevel/FastP2Main.lean).
Faithful refinement candidate of TwoLevel/ExecFastCore.lean, extending P1 with:
 1. Destructured scratch-array inner loops (dsBuf, domBuf mutated in-place with rc=1, zero StP2 reallocation per loop iter).
 2. Local availability bitmasks loc : Array UInt32 (bit k = avail[touch[d][k]] == 1), maintained via colBits on sel/restore.
 3. Pairwise sharedMask : Array UInt32 (sharedMask[a*m+b] = positions of touch[a] also in touch[b]), so:
 - pairOK becomes 1 bitwise AND: (loc[a] &&& sharedMask[a*m+b]) == 0 (no List Nat walk, no avail lookup);
 - S0 initial domain domBuf[k] := loc[d] (eliminates availMask completely);
 - K leaf becomes loc[d] == 0.
 4. Fused sel loop (flips synd/odd and clears loc bit in a single pass, zero Prod allocation).
-/
import TwoLevel.ExecFastCore

namespace CDCert
namespace TwoLevel
namespace ExecP2
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## Packed 64-bit varint decoder -/

@[inline] def rdvNone : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Sound fallback for >= 3-byte varints (delegates directly to frozen `Exec.rdv`, rejecting values >= 2^31). -/
def rdv64Slow (data : ByteArray) (pn : Nat) : UInt64 :=
  match Exec.rdv data pn with
  | none => rdvNone
  | some (v, q) =>
    if v < 2147483648 && q < 2147483648 then
      v.toUInt64 ||| (q.toUInt64 <<< 32)
    else rdvNone

@[inline] def rdv64 (data : ByteArray) (p : UInt32) : UInt64 :=
  let pn := p.toNat
  if pn < data.size then
    let b0 := (data.get! pn).toUInt32
    if b0 < 128 then
      b0.toUInt64 ||| ((p + 1).toUInt64 <<< 32)
    else
      let pn1 := pn + 1
      if pn1 < data.size then
        let b1 := (data.get! pn1).toUInt32
        if b1 < 128 then
          let v : UInt32 := (b0 &&& (0x7f : UInt32)) ||| (b1 <<< (7 : UInt32))
          v.toUInt64 ||| ((p + 2).toUInt64 <<< 32)
        else
          rdv64Slow data pn
      else rdvNone
  else rdvNone

@[inline] def rdvVal (r : UInt64) : UInt32 := r.toUInt32
@[inline] def rdvPos (r : UInt64) : UInt32 := (r >>> 32).toUInt32

/-! ## Precomputed tables -/

structure PreP2 where
  m : UInt32
  mNat : Nat
  ok32 : Bool
  covT32 : Array UInt32
  sharedMask : Array UInt32
  colBits : Array (List (Nat × UInt32))
  fpre : Pre

def maxTouchLen (touch : Array (List Nat)) : Nat :=
  touch.foldl (fun acc l => max acc l.length) 0

def pmask32 (p : Nat → Bool) : List Nat → UInt32 → UInt32 → UInt32
  | [], _, acc => acc
  | c :: cs, bit, acc => pmask32 p cs (bit <<< 1) (if p c then acc ||| bit else acc)

def addTouchBitsP2 (n d : Nat) : List Nat → UInt32 → Array (List (Nat × UInt32)) → Array (List (Nat × UInt32))
  | [], _, cb => cb
  | c :: cs, bit, cb =>
    let cb' := if c < n then cb.modify c (fun l => (d, bit) :: l) else cb
    addTouchBitsP2 n d cs (bit <<< 1) cb'

def buildColBitsAux (M : Mx) : Nat → Array (List (Nat × UInt32)) → Array (List (Nat × UInt32))
  | 0, cb => cb
  | d + 1, cb => buildColBitsAux M d (addTouchBitsP2 M.n d (M.touch.getD d []) 1 cb)

def buildColBits (M : Mx) : Array (List (Nat × UInt32)) :=
  buildColBitsAux M M.m (Array.replicate M.n [])

def mkPreP2 (M : Mx) : PreP2 :=
  let fp := mkPre M
  let ok32 := maxTouchLen M.touch ≤ 32 && M.m < 65536
  let covT32 := fp.covT.map (fun x => x.toUInt32)
  let sharedMask := Array.ofFn (fun i : Fin (M.m * M.m) =>
    let a := i.val / M.m
    let b := i.val % M.m
    if a != b then
      let tb := M.touch.getD b []
      pmask32 (fun c => tb.contains c) (M.touch.getD a []) 1 0
    else 0)
  let colBits := buildColBits M
  ⟨M.m.toUInt32, M.m, ok32, covT32, sharedMask, colBits, fp⟩

def availMask32 (avail : ByteArray) : List Nat → UInt32 → UInt32 → UInt32
  | [], _, acc => acc
  | c :: cs, bit, acc =>
    availMask32 avail cs (bit <<< 1) (if avail.get! c == 1 then acc ||| bit else acc)

def initLoc (M : Mx) (avail : ByteArray) : Array UInt32 :=
  Array.ofFn (fun d : Fin M.m => availMask32 avail (M.touch.getD d.val []) 1 0)

/-! ## Unboxed UInt32 S0 & packing helpers -/

/-- Returns 0 = some false, 1 = some true, 2 = none. -/
def scanB32 (P : PreP2) (ds : Array UInt32) (D : Array UInt32) (n d i j : UInt32) (par : UInt8) : UInt8 :=
  if h : j.toNat < n.toNat then
    if j == i then scanB32 P ds D n d i (j + 1) par else
    let Dj := D.getD j.toNat 0
    let e := ds.getD j.toNat 0
    let x := P.covT32.getD (e * P.m + d).toNat 0 &&& Dj
    if x == 0 then scanB32 P ds D n d i (j + 1) par
    else if x == Dj then scanB32 P ds D n d i (j + 1) (par ^^^ 1)
    else 2
  else par
termination_by n.toNat - j.toNat
decreasing_by all_goals (have := UInt32.toNat_lt n; simp only [UInt32.toNat_add, UInt32.toNat_one]; omega)

def anyDomZero (D : Array UInt32) (n j : UInt32) : Bool :=
  if h : j.toNat < n.toNat then
    if D.getD j.toNat 0 == 0 then true else anyDomZero D n (j + 1)
  else false
termination_by n.toNat - j.toNat
decreasing_by all_goals (have := UInt32.toNat_lt n; simp only [UInt32.toNat_add, UInt32.toNat_one]; omega)

/-- Combined nodup + bitwise O(1) pairOK against dsBuf[0..k-1] using loc[a] &&& sharedMask[a*m+d]. -/
def nodupAndPairOK (P : PreP2) (loc : Array UInt32) (ds : Array UInt32) (d k j : UInt32) : Bool :=
  if h : j.toNat < k.toNat then
    let a := ds.getD j.toNat 0
    if a == d then false
    else if (loc.getD a.toNat 0 &&& P.sharedMask.getD (a * P.m + d).toNat 0) != 0 then false
    else nodupAndPairOK P loc ds d k (j + 1)
  else true
termination_by k.toNat - j.toNat
decreasing_by all_goals (have := UInt32.toNat_lt k; simp only [UInt32.toNat_add, UInt32.toNat_one]; omega)

/-! ## Fast state (identical logical state to St1 + loc + leaf-local scratch arrays + ok flag) -/

structure StP2 where
  avail : ByteArray
  synd : ByteArray
  loc : Array UInt32
  odd : Nat
  logm : Nat
  chosen : List Nat
  pos : UInt32
  nodes : Nat
  ok : Bool
  dsBuf : Array UInt32
  domBuf : Array UInt32

@[inline] def failP2 (st : StP2) : StP2 := { st with ok := false }

/-- Fused select: flips synd/odd and clears loc bit for every (d, bit) in colBits[c] in one pass. -/
def selLoop : List (Nat × UInt32) → ByteArray → Array UInt32 → Nat →
    ByteArray → Nat → List Nat → UInt32 → Nat → Array UInt32 → Array UInt32 → StP2
  | [], synd, loc, odd, avail, logm, chosen, pos, nodes, dsBuf, domBuf =>
    ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, true, dsBuf, domBuf⟩
  | (d, bit) :: rest, synd, loc, odd, avail, logm, chosen, pos, nodes, dsBuf, domBuf =>
    let v := synd.get! d
    let synd' := synd.set! d (1 - v)
    let odd' := if v == 0 then odd + 1 else odd - 1
    let loc' := loc.set! d (loc.getD d 0 &&& (~~~bit))
    selLoop rest synd' loc' odd' avail logm chosen pos nodes dsBuf domBuf

@[inline] def selP2 (M : Mx) (P : PreP2) (c : Nat) (st : StP2) : StP2 :=
  match st with
  | ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, _, dsBuf, domBuf⟩ =>
    selLoop (P.colBits.getD c []) synd loc odd (avail.set! c 0)
      (logm ^^^ M.lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf

/-- Fused deselect: flips synd/odd without boxing a Prod; avail and loc are unchanged. -/
def deselLoop : List Nat → ByteArray → Nat →
    ByteArray → Array UInt32 → Nat → List Nat → UInt32 → Nat → Array UInt32 → Array UInt32 → StP2
  | [], synd, odd, avail, loc, logm, chosen, pos, nodes, dsBuf, domBuf =>
    ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, true, dsBuf, domBuf⟩
  | d :: rest, synd, odd, avail, loc, logm, chosen, pos, nodes, dsBuf, domBuf =>
    let v := synd.get! d
    let synd' := synd.set! d (1 - v)
    let odd' := if v == 0 then odd + 1 else odd - 1
    deselLoop rest synd' odd' avail loc logm chosen pos nodes dsBuf domBuf

@[inline] def deselP2 (M : Mx) (c : Nat) (st : StP2) : StP2 :=
  match st with
  | ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, _, dsBuf, domBuf⟩ =>
    deselLoop (M.supp.getD c []) synd odd avail loc
      (logm ^^^ M.lab.getD c 0) chosen.tail pos nodes dsBuf domBuf

def restoreLocBits : List (Nat × UInt32) → Array UInt32 → Array UInt32
  | [], loc => loc
  | (d, bit) :: rest, loc => restoreLocBits rest (loc.set! d (loc.getD d 0 ||| bit))

def restoreLoop (P : PreP2) : List Nat → ByteArray → Array UInt32 →
    ByteArray → Nat → Nat → List Nat → UInt32 → Nat → Array UInt32 → Array UInt32 → StP2
  | [], avail, loc, synd, odd, logm, chosen, pos, nodes, dsBuf, domBuf =>
    ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, true, dsBuf, domBuf⟩
  | c :: cs, avail, loc, synd, odd, logm, chosen, pos, nodes, dsBuf, domBuf =>
    let avail' := avail.set! c 1
    let loc' := restoreLocBits (P.colBits.getD c []) loc
    restoreLoop P cs avail' loc' synd odd logm chosen pos nodes dsBuf domBuf

@[inline] def restoreP2 (P : PreP2) (cs : List Nat) (st : StP2) : StP2 :=
  match st with
  | ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, _, dsBuf, domBuf⟩ =>
    restoreLoop P cs avail loc synd odd logm chosen pos nodes dsBuf domBuf

/-! ## Zero-allocation destructured streaming P and S loops -/

/-- Destructured P leaf loop: mutates dsBuf in-place (rc=1, zero StP2 alloc), packs StP2 once at exit. -/
def checkPLoop (P : PreP2) (data : ByteArray) (synd : ByteArray) (loc : Array UInt32)
    (n k p : UInt32) (dsBuf : Array UInt32)
    (avail : ByteArray) (odd logm : Nat) (chosen : List Nat) (nodes : Nat) (domBuf : Array UInt32) : StP2 :=
  if h : k.toNat < n.toNat then
    let r := rdv64 data p
    if r == rdvNone then
      ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
    else
      let d := rdvVal r
      let p' := rdvPos r
      if d < P.m && synd.get! d.toNat == 1 && nodupAndPairOK P loc dsBuf d k 0 then
        checkPLoop P data synd loc n (k + 1) p' (dsBuf.set! k.toNat d) avail odd logm chosen nodes domBuf
      else
        ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
  else
    ⟨avail, synd, loc, odd, logm, chosen, p, nodes, true, dsBuf, domBuf⟩
termination_by n.toNat - k.toNat
decreasing_by all_goals (have := UInt32.toNat_lt n; simp only [UInt32.toNat_add, UInt32.toNat_one]; omega)

/-- Destructured S leaf steps + terminal check: mutates domBuf in-place (rc=1), packs StP2 once at exit. -/
def checkSSteps (P : PreP2) (data : ByteArray) (synd : ByteArray) (dsBuf : Array UInt32)
    (n : UInt32) (rem : Nat) (p : UInt32) (domBuf : Array UInt32)
    (avail : ByteArray) (loc : Array UInt32) (odd logm : Nat) (chosen : List Nat) (nodes : Nat) : StP2 :=
  match rem with
  | 0 =>
    let rtd := rdv64 data p
    if rtd == rdvNone then
      ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
    else
      let td := rdvVal rtd
      let p5 := rdvPos rtd
      if td < P.m then
        if anyDomZero domBuf n 0 then
          ⟨avail, synd, loc, odd, logm, chosen, p5, nodes, true, dsBuf, domBuf⟩
        else
          let par := scanB32 P dsBuf domBuf n td n 0 0
          let ok := par != 2 && (par != (if synd.get! td.toNat == 1 then 1 else 0))
          ⟨avail, synd, loc, odd, logm, chosen, p5, nodes, ok, dsBuf, domBuf⟩
      else
        ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
  | rem' + 1 =>
    let r1 := rdv64 data p
    if r1 == rdvNone then
      ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
    else
      let d := rdvVal r1
      let p1 := rdvPos r1
      let r2 := rdv64 data p1
      if r2 == rdvNone then
        ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
      else
        let i := rdvVal r2
        let p2 := rdvPos r2
        if d < P.m && i < n then
          let par := scanB32 P dsBuf domBuf n d i 0 0
          if par == 2 then
            ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
          else
            let tgt : UInt8 := if synd.get! d.toNat == 1 then 1 else 0
            let Di := domBuf.getD i.toNat 0
            let ei := dsBuf.getD i.toNat 0
            let cv := P.covT32.getD (ei * P.m + d).toNat 0 &&& Di
            let newD := if tgt != par then cv else Di ^^^ cv
            checkSSteps P data synd dsBuf n rem' p2 (domBuf.set! i.toNat newD) avail loc odd logm chosen nodes
        else
          ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩

/-- Destructured S leaf detector reader: fills dsBuf and domBuf := loc[d] in-place, then tails directly into checkSSteps. -/
def checkSReadDs (P : PreP2) (data : ByteArray) (synd : ByteArray) (loc : Array UInt32)
    (n k p : UInt32) (dsBuf domBuf : Array UInt32)
    (avail : ByteArray) (odd logm : Nat) (chosen : List Nat) (nodes : Nat) : StP2 :=
  if h : k.toNat < n.toNat then
    let r := rdv64 data p
    if r == rdvNone then
      ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
    else
      let d := rdvVal r
      let p' := rdvPos r
      if d < P.m && synd.get! d.toNat == 1 && nodupAndPairOK P loc dsBuf d k 0 then
        let mask := loc.getD d.toNat 0
        checkSReadDs P data synd loc n (k + 1) p' (dsBuf.set! k.toNat d) (domBuf.set! k.toNat mask)
          avail odd logm chosen nodes
      else
        ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
  else
    let rns := rdv64 data p
    if rns == rdvNone then
      ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
    else
      let ns := (rdvVal rns).toNat
      let p3 := rdvPos rns
      checkSSteps P data synd dsBuf n ns p3 domBuf avail loc odd logm chosen nodes
termination_by n.toNat - k.toNat
decreasing_by all_goals (have := UInt32.toNat_lt n; simp only [UInt32.toNat_add, UInt32.toNat_one]; omega)

/-! ## The L1 node (faithful refinement of ExecF.node1) -/

section L1P2
variable (P : PreP2) (M : Mx) (W : UInt32) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)

mutual
def nodeP2 (fuel : Nat) (w : UInt32) (st0 : StP2) : StP2 :=
  match st0 with
  | ⟨avail, synd, loc, odd, logm, chosen, pos, nodes0, _, dsBuf, domBuf⟩ =>
    let nodes := nodes0 + 1
    if pos.toNat < data.size then
      let t := data.get! pos.toNat
      let p1 := pos + 1
      if t == 80 then -- 'P' (66%)
        let r := rdv64 data p1
        if r == rdvNone then ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩ else
        let n := rdvVal r
        let p2 := rdvPos r
        if W - w < n && n.toNat ≤ dsBuf.size then
          checkPLoop P data synd loc n 0 p2 dsBuf avail odd logm chosen nodes domBuf
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else if t == 83 then -- 'S' (22%)
        let r := rdv64 data p1
        if r == rdvNone then ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩ else
        let n := rdvVal r
        let p2 := rdvPos r
        if n == W - w && 0 < n && n.toNat ≤ dsBuf.size then
          checkSReadDs P data synd loc n 0 p2 dsBuf domBuf avail odd logm chosen nodes
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else if t == 66 then -- 'B' (7%)
        let r := rdv64 data p1
        if r == rdvNone then ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩ else
        let d := rdvVal r
        let p2 := rdvPos r
        if d < P.m && synd.get! d.toNat == 1 then
          let choices := (M.touch.getD d.toNat []).filter (fun c => avail.get! c == 1)
          match fuel with
          | 0 => ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
          | f + 1 =>
            let st' := kidsP2 f (w + 1) choices ⟨avail, synd, loc, odd, logm, chosen, p2, nodes, true, dsBuf, domBuf⟩
            if st'.ok then restoreP2 P choices st' else st'
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else if t == 87 then -- 'W' (4%)
        if decide (odd > 0) && W ≤ w then
          ⟨avail, synd, loc, odd, logm, chosen, p1, nodes, true, dsBuf, domBuf⟩
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else if t == 75 then -- 'K' (<1%)
        let r := rdv64 data p1
        if r == rdvNone then ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩ else
        let d := rdvVal r
        let p2 := rdvPos r
        if d < P.m && synd.get! d.toNat == 1 && loc.getD d.toNat 0 == 0 then
          ⟨avail, synd, loc, odd, logm, chosen, p2, nodes, true, dsBuf, domBuf⟩
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else if t == 90 then -- 'Z' (<1%)
        if odd == 0 && logm == 0 then
          ⟨avail, synd, loc, odd, logm, chosen, p1, nodes, true, dsBuf, domBuf⟩
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else if t == 69 then -- 'E' (<1%)
        let r := rdv64 data p1
        if r == rdvNone then ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩ else
        let g := (rdvVal r).toNat
        let p2 := rdvPos r
        if odd == 0 && logm != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) chosen) then
          ⟨avail, synd, loc, odd, logm, chosen, p2, nodes, true, dsBuf, domBuf⟩
        else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
      else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
    else ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, false, dsBuf, domBuf⟩
termination_by (fuel, 0)

def kidsP2 (fuel : Nat) (w : UInt32) : List Nat → StP2 → StP2
  | [], st => st
  | c :: cs, st =>
    let st' := nodeP2 fuel w (selP2 M P c st)
    if st'.ok then kidsP2 fuel w cs (deselP2 M c st') else st'
termination_by l => (fuel, l.length + 1)
end

def taskP2Nodes (Wnat : Nat) (s : Snap) (fuel : Nat) : Option Nat :=
  let cap := M.m + 1
  let loc0 := initLoc M s.avail
  let st0 : StP2 := ⟨s.avail, s.synd, loc0, s.odd, s.logm, s.chosen, 0, 0, true,
                     Array.replicate cap 0, Array.replicate cap 0⟩
  let st := nodeP2 P M Wnat.toUInt32 G list data fuel s.chosen.length.toUInt32 st0
  if st.ok && st.pos.toNat == data.size then some st.nodes else none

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

def taskP2Checked (Wnat : Nat) (s : Snap) (fuel : Nat) : Option Nat :=
  if P.ok32 && data.size < 2147483648 && Wnat < 1024 &&
      s.avail.size == M.n && s.synd.size == M.m &&
      s.chosen.length + fuel < 2147483648 &&
      availOKAux s.avail M.n && syndOKAux s.synd M.m s.odd then
    taskP2Nodes P M G list data Wnat s fuel
  else
    match ExecF.node1 P.fpre M Wnat G list data false fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => none
    | some st => if st.pos == data.size then some st.nodes else none

def taskP2 (Wnat : Nat) (s : Snap) (fuel : Nat) : Bool :=
  if P.ok32 && data.size < 2147483648 && Wnat < 1024 &&
      s.avail.size == M.n && s.synd.size == M.m &&
      s.chosen.length + fuel < 2147483648 &&
      availOKAux s.avail M.n && syndOKAux s.synd M.m s.odd then
    (taskP2Nodes P M G list data Wnat s fuel).isSome
  else
    ExecF.task1 P.fpre M Wnat G list data s fuel

end L1P2
end ExecP2
end TwoLevel
end CDCert
