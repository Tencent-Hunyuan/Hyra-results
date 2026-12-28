/-
TwoLevel/ExecCore.lean — executable core of the two-level checker (Mathlib-free, total, fuel-bounded). v2 (speed,
before any proof): incidence table `incOf` for column/detector coverage, varint by multiplication, one-pass `scanFix`
in `stepX` (same accept set as v1's others-list form).
Executable reference core paired with TwoLevel/ExecSpec.lean.
Reuses the frozen single-level modules unchanged: `Cols` (Core), `SymW`/`symOK`/`permOK`/`rowsOK`/`parity`
(CoreAll), `Mx`/`ofCols`/`flipDets`/`markDs`/`unmarkDs` (FastCore).

Trace records (LEB128 varints after a one-byte tag), as written by the producers e1tr2 / l2tr:
 L1: B d | E g | Z | W | K d | P n d1..dn | S n d1..dn ns (d i)^ns td | X (task cut, prepass only)
 L2: (first record) R k0, then B d | Z | W | D | U | K d | P n d.. | T n d..
-/
import CDCert.CoreAll
import CDCert.FastCore

namespace CDCert
namespace TwoLevel
namespace Exec
open CDCert.Fast

/-! ## Byte decoding -/

def rdvAux (data : ByteArray) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, p, acc, pw =>
    if p < data.size then
      let x := (data.get! p).toNat
      let acc := acc + (x % 128) * pw
      if x < 128 then some (acc, p + 1) else rdvAux data f (p + 1) acc (pw * 128)
    else none

/-- LEB128 varint at position p (at most 10 bytes). -/
def rdv (data : ByteArray) (p : Nat) : Option (Nat × Nat) := rdvAux data 10 p 0 1

def rdvs (data : ByteArray) : Nat → Nat → Option (List Nat × Nat)
  | 0, p => some ([], p)
  | k + 1, p => match rdv data p with
    | none => none
    | some (x, q) => match rdvs data k q with
      | none => none
      | some (xs, r) => some (x :: xs, r)

/-- A count followed by that many varints. -/
def rdList (data : ByteArray) (p : Nat) : Option (List Nat × Nat) :=
  match rdv data p with
  | none => none
  | some (n, q) => rdvs data n q

def rdPairs (data : ByteArray) : Nat → Nat → Option (List (Nat × Nat) × Nat)
  | 0, p => some ([], p)
  | k + 1, p => match rdv data p with
    | none => none
    | some (a, q) => match rdv data q with
      | none => none
      | some (b, r) => match rdPairs data k r with
        | none => none
        | some (xs, s) => some ((a, b) :: xs, s)

/-! ## Level 1 (E' code `M = ofCols E`) -/

/-- Snapshot of an L1 state at a task cut: availability, syndrome, odd counter, logical mask, chosen columns. -/
structure Snap where
  avail : ByteArray
  synd : ByteArray
  odd : Nat
  logm : Nat
  chosen : List Nat

/-- In-place L1 state (FastCore style) plus the chosen columns (for EMIT) and the task cuts met so far. -/
structure St1 where
  avail : ByteArray
  synd : ByteArray
  seen : ByteArray
  odd : Nat
  logm : Nat
  chosen : List Nat
  pos : Nat
  nodes : Nat
  cuts : List Snap

/-- Select column c: unavailable, detectors toggled, logical mask, pushed on `chosen`. -/
def sel1 (M : Mx) (c : Nat) (st : St1) : St1 :=
  match st with
  | ⟨avail, synd, seen, odd, logm, chosen, pos, nodes, cuts⟩ =>
    let (synd, odd) := flipDets (M.supp.getD c []) synd odd
    ⟨avail.set! c 0, synd, seen, odd, logm ^^^ M.lab.getD c 0, c :: chosen, pos, nodes, cuts⟩

/-- Deselect column c (it stays unavailable: sibling exclusion). -/
def desel1 (M : Mx) (c : Nat) (st : St1) : St1 :=
  match st with
  | ⟨avail, synd, seen, odd, logm, chosen, pos, nodes, cuts⟩ =>
    let (synd, odd) := flipDets (M.supp.getD c []) synd odd
    ⟨avail, synd, seen, odd, logm ^^^ M.lab.getD c 0, chosen.tail, pos, nodes, cuts⟩

def restore1 : List Nat → St1 → St1
  | [], st => st
  | c :: cs, st => restore1 cs { st with avail := st.avail.set! c 1 }

def setPos1 (p : Nat) (st : St1) : St1 := { st with pos := p }
def bump1 (st : St1) : St1 := { st with nodes := st.nodes + 1 }

/-- Packing disjointness on the scratch array (FastCore `markDs`/`unmarkDs`). -/
def pack1 (M : Mx) (ds : List Nat) (st : St1) : Option St1 :=
  match markDs M st.avail ds st.seen with
  | none => none
  | some s => some { st with seen := unmarkDs M ds s }

/-- Incidence table of M: byte c * m + d is 1 iff column c touches detector d. -/
def incOf (M : Mx) : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate (M.n * M.m) 0)
  for c in [0:M.n] do
    for d in M.supp.getD c [] do
      if d < M.m then t := t.set! (c * M.m + d) 1
  return t

/-- Column c touches detector d, read from the incidence table `inc = incOf M`. -/
@[inline] def cov (M : Mx) (inc : ByteArray) (c d : Nat) : Bool := inc.get! (c * M.m + d) == 1


def fixedAt (M : Mx) (inc : ByteArray) (d : Nat) (Dj : List Nat) : Bool :=
  Dj.all (fun c => cov M inc c d) || Dj.all (fun c => !cov M inc c d)

def allCov (M : Mx) (inc : ByteArray) (d : Nat) (Dj : List Nat) : Bool := !Dj.isEmpty && Dj.all (fun c => cov M inc c d)

/-- One recorded slack-0 step (TwoLevelSpec `applyStep`, on column-index lists). -/
def scanFix (M : Mx) (inc : ByteArray) (d i : Nat) : Nat → List (List Nat) → Option Bool
  | _, [] => some false
  | j, Dj :: rest => match scanFix M inc d i (j + 1) rest with
    | none => none
    | some par => if j == i then some par else if fixedAt M inc d Dj then some (par != allCov M inc d Dj) else none

def stepX (M : Mx) (inc : ByteArray) (synd : ByteArray) (D : List (List Nat)) (st : Nat × Nat) : Option (List (List Nat)) :=
  let d := st.1
  let i := st.2
  let tgt : Bool := synd.get! d == 1
  if i < D.length then
    match scanFix M inc d i 0 D with
    | none => none
    | some fixedpar => some (D.set i ((D.getD i []).filter (fun c => cov M inc c d == (tgt != fixedpar))))
  else none

/-- Terminal detector (TwoLevelSpec `terminalOK`). -/
def termX (M : Mx) (inc : ByteArray) (synd : ByteArray) (D : List (List Nat)) (td : Nat) : Bool :=
  D.all (fixedAt M inc td) && (((D.filter (allCov M inc td)).length % 2 == 1) != (synd.get! td == 1))

/-- A recorded slack-0 derivation (TwoLevelSpec `derivWipe`): domains = available columns through each packed
detector. -/
def wipeX (M : Mx) (inc : ByteArray) (st : St1) (ds : List Nat) (steps : List (Nat × Nat)) (td : Nat) : Bool :=
  decide (td < M.m) && steps.all (fun s => decide (s.1 < M.m)) &&
  match steps.foldlM (stepX M inc st.synd)
      (ds.map (fun d => (M.touch.getD d []).filter (fun c => st.avail.get! c == 1))) with
  | none => false
  | some D => D.any (·.isEmpty) || termX M inc st.synd D td

/-- Sorted image of a column list under an array permutation. -/
def imageSorted (g : Array Nat) (l : List Nat) : List Nat := (l.map (fun c => g.getD c 0)).mergeSort (· ≤ ·)

section L1
variable (M : Mx) (inc : ByteArray) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (cutsOK : Bool)

mutual
/-- One L1 node (records of TwoLevelSpec `Trace1`, plus the task cut 'X' when `cutsOK`). -/
def node1 (fuel : Nat) (st0 : St1) : Option St1 :=
  let st := bump1 st0
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    let w := st.chosen.length
    if t = 66 then -- 'B'
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 then
          let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kids1 f choices (setPos1 p2 st) with
            | none => none
            | some st' => some (restore1 choices st')
        else none
    else if t = 69 then -- 'E'
      match rdv data p1 with
      | none => none
      | some (g, p2) =>
        if st.odd == 0 && st.logm != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) st.chosen) then some (setPos1 p2 st) else none
    else if t = 90 then -- 'Z'
      if st.odd == 0 && st.logm == 0 then some (setPos1 p1 st) else none
    else if t = 87 then -- 'W'
      if decide (st.odd > 0) && decide (W ≤ w) then some (setPos1 p1 st) else none
    else if t = 75 then -- 'K'
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some (setPos1 p2 st) else none
    else if t = 80 then -- 'P'
      match rdList data p1 with
      | none => none
      | some (ds, p2) =>
        if decide (W - w < ds.length) && decide ds.Nodup && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
        then pack1 M ds (setPos1 p2 st) else none
    else if t = 83 then -- 'S'
      match rdList data p1 with
      | none => none
      | some (ds, p2) => match rdv data p2 with
        | none => none
        | some (ns, p3) => match rdPairs data ns p3 with
          | none => none
          | some (steps, p4) => match rdv data p4 with
            | none => none
            | some (td, p5) =>
              if decide (ds.length = W - w) && decide (0 < ds.length) && decide ds.Nodup &&
                  ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) && wipeX M inc st ds steps td
              then pack1 M ds (setPos1 p5 st) else none
    else if t = 88 then -- 'X' (task cut)
      if cutsOK then
        some { setPos1 p1 st with cuts := ⟨st.avail, st.synd, st.odd, st.logm, st.chosen⟩ :: st.cuts }
      else none
    else none
  else none
termination_by (fuel, 0)

def kids1 (fuel : Nat) : List Nat → St1 → Option St1
  | [], st => some st
  | c :: cs, st =>
    match node1 fuel (sel1 M c st) with
    | none => none
    | some st' => kids1 fuel cs (desel1 M c st')
termination_by l => (fuel, l.length + 1)
end

/-- Root state of orbit root r: available = {c ≠ r : key r ≤ key c}, r selected. -/
def rootSt1 (keys : Array Nat) (r : Nat) : St1 :=
  let avail := ByteArray.mk (Array.ofFn (fun c : Fin M.n =>
    if c.val ≠ r && keys.getD r 0 ≤ keys.getD c.val 0 then (1 : UInt8) else 0))
  sel1 M r ⟨avail, ByteArray.mk (Array.replicate M.m 0), ByteArray.mk (Array.replicate M.n 0), 0, 0, [], 0, 0, []⟩

/-- The prepass of root r (whole tree when it has no task cuts): accepted record stream, exactly consumed. -/
def prepass1 (keys : Array Nat) (r : Nat) (fuel : Nat) : Option St1 :=
  match node1 M (incOf M) W G list data true fuel (rootSt1 M keys r) with
  | none => none
  | some st => if st.pos == data.size then some st else none

/-- The j-th task (in prepass order) resumed from its cut snapshot: accepted, exactly consumed, no cuts. -/
def task1 (s : Snap) (fuel : Nat) : Bool :=
  match node1 M (incOf M) W G list data false fuel ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
  | none => false
  | some st => st.pos == data.size
end L1

/-! ## Level 2 (reduced DEM `MR = ofCols R`; class map `cmap`: entry ≥ ne means "no class") -/

structure St2 where
  avail : ByteArray
  synd : ByteArray
  seen : ByteArray
  odd : Nat
  logm : Nat
  w : Nat              -- number of chosen columns
  cnt : Array Nat      -- chosen columns per class
  u : Nat              -- uncovered required classes
  pos : Nat
  nodes : Nat

section L2
variable (MR : Mx) (cmap : Array Nat) (byCls : Array (List Nat)) (ne : Nat) (y : List Nat) (W : Nat) (data : ByteArray)

def sel2 (c : Nat) (st : St2) : St2 :=
  match st with
  | ⟨avail, synd, seen, odd, logm, w, cnt, u, pos, nodes⟩ =>
    let (synd, odd) := flipDets (MR.supp.getD c []) synd odd
    let k := cmap.getD c ne
    if k < ne then
      let u := if y.contains k && cnt.getD k 0 == 0 then u - 1 else u
      ⟨avail.set! c 0, synd, seen, odd, logm ^^^ MR.lab.getD c 0, w + 1, cnt.modify k (· + 1), u, pos, nodes⟩
    else ⟨avail.set! c 0, synd, seen, odd, logm ^^^ MR.lab.getD c 0, w + 1, cnt, u, pos, nodes⟩

def desel2 (c : Nat) (st : St2) : St2 :=
  match st with
  | ⟨avail, synd, seen, odd, logm, w, cnt, u, pos, nodes⟩ =>
    let (synd, odd) := flipDets (MR.supp.getD c []) synd odd
    let k := cmap.getD c ne
    if k < ne then
      let cnt := cnt.modify k (· - 1)
      let u := if y.contains k && cnt.getD k 0 == 0 then u + 1 else u
      ⟨avail, synd, seen, odd, logm ^^^ MR.lab.getD c 0, w - 1, cnt, u, pos, nodes⟩
    else ⟨avail, synd, seen, odd, logm ^^^ MR.lab.getD c 0, w - 1, cnt, u, pos, nodes⟩

def restore2 : List Nat → St2 → St2
  | [], st => st
  | c :: cs, st => restore2 cs { st with avail := st.avail.set! c 1 }

def pack2 (ds : List Nat) (st : St2) : Option St2 :=
  match markDs MR st.avail ds st.seen with
  | none => none
  | some s => some { st with seen := unmarkDs MR ds s }

/-- Column c (if available) carries a still-uncovered required class. -/
def hotCol (st : St2) (c : Nat) : Bool :=
  let k := cmap.getD c ne
  decide (k < ne) && y.contains k && st.cnt.getD k 0 == 0

mutual
def node2 (fuel : Nat) (st0 : St2) : Option St2 :=
  let st : St2 := { st0 with nodes := st0.nodes + 1 }
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    if t = 66 then -- 'B'
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < MR.m) && st.synd.get! d == 1 then
          let choices := (MR.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kids2 f choices { st with pos := p2 } with
            | none => none
            | some st' => some (restore2 choices st')
        else none
    else if t = 90 then -- 'Z'
      if decide (0 < st.w) && st.odd == 0 && st.logm == 0 then some { st with pos := p1 } else none
    else if t = 87 then -- 'W'
      if decide (st.odd > 0) && decide (W ≤ st.w) then some { st with pos := p1 } else none
    else if t = 68 then -- 'D'
      if y.any (fun k => st.cnt.getD k 0 == 0 && (byCls.getD k []).all (fun c => st.avail.get! c == 0))
      then some { st with pos := p1 } else none
    else if t = 85 then -- 'U'
      if decide (st.w < W) && decide (W - st.w < st.u) then some { st with pos := p1 } else none
    else if t = 75 then -- 'K'
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < MR.m) && st.synd.get! d == 1 && (MR.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some { st with pos := p2 } else none
    else if t = 80 || t = 84 then -- 'P' / 'T'
      match rdList data p1 with
      | none => none
      | some (ds, p2) =>
        let base := decide ds.Nodup && ds.all (fun d => decide (d < MR.m) && st.synd.get! d == 1)
        let bound := if t = 80 then decide (W - st.w < ds.length) else
          decide (W - st.w < st.u + ds.length) &&
            ds.all (fun d => (MR.touch.getD d []).all (fun c => st.avail.get! c == 0 || !hotCol cmap ne y st c))
        if base && bound then pack2 MR ds { st with pos := p2 } else none
    else none
  else none
termination_by (fuel, 0)

def kids2 (fuel : Nat) : List Nat → St2 → Option St2
  | [], st => some st
  | c :: cs, st =>
    match node2 fuel (sel2 MR cmap ne y c st) with
    | none => none
    | some st' => kids2 fuel cs (desel2 MR cmap ne y c st')
termination_by l => (fuel, l.length + 1)
end

/-- One L2 block for y: first record 'R' k0 (k0 ∈ y), the root branches over all columns of class k0 in increasing
order (sibling exclusion), the block is exactly consumed. -/
def l2OK (fuel : Nat) : Bool :=
  if 0 < data.size then
    (data.get! 0).toNat == 82 &&
    match rdv data 1 with
    | none => false
    | some (k0, p) =>
      y.contains k0 &&
      let st : St2 := ⟨ByteArray.mk (Array.replicate MR.n 1), ByteArray.mk (Array.replicate MR.m 0),
        ByteArray.mk (Array.replicate MR.n 0), 0, 0, 0, Array.replicate ne 0, y.length, p, 0⟩
      match kids2 MR cmap byCls ne y W data fuel (byCls.getD k0 []) st with
      | none => false
      | some st' => st'.pos == data.size
  else false
end L2

/-! ## Plan checks -/

/-- Membership table of the span rows: tab[i * Rm + d] = 1 iff d ∈ span[i]. -/
def spanTab (Em Rm : Nat) (span : Array (List Nat)) : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate (Em * Rm) 0)
  for i in [0:Em] do
    for d in span.getD i [] do
      if d < Rm then t := t.set! (i * Rm + d) 1
  return t

/-- Projection witness: well-formed matrices with the same logical rows; class map entries in range or "none"
(≥ E.n); a class-carrying column has exactly its class's logical rows, a class-less column none; SPAN: for every
E' row i and R column c, [i ∈ supp of c's class] = parity of span[i] ∩ supp(c). -/
def projOK (R E : Cols) (cmap : Array Nat) (span : Array (List Nat)) : Bool :=
  let tab := spanTab E.m R.m span
  decide R.WF && decide E.WF && R.k == E.k && cmap.size == R.n && rowsOK E.m R.m span &&
  (List.range R.n).all (fun c =>
    let k := cmap.getD c E.n
    (if k < E.n then (List.range R.k).all (fun j => (R.lab.getD c []).contains j == (E.lab.getD k []).contains j)
     else (R.lab.getD c []).isEmpty) &&
    (List.range E.m).all (fun i =>
      (decide (k < E.n) && (E.supp.getD k []).contains i) ==
        ((R.supp.getD c []).foldl (fun acc d => acc != (tab.get! (i * R.m + d) == 1)) false)))

/-- byCls[k] = the R columns of class k, in increasing order. -/
def byClsOK (Rn ne : Nat) (cmap : Array Nat) (byCls : Array (List Nat)) : Bool :=
  byCls.size == ne && (List.range ne).all (fun k => byCls.getD k [] == (List.range Rn).filter (fun c => cmap.getD c ne == k))

/-- The listed E' symmetries: each checked by `symOK` (with the orbit keys), the identity present, closed under
composition, every column mapped onto a listed root by some element; roots in range. -/
def groupOK (E : Cols) (keys roots : Array Nat) (G : List SymW) : Bool :=
  G.all (symOK E false keys) &&
  G.any (fun w => (List.range E.n).all (fun c => w.g.getD c 0 == c)) &&
  G.all (fun a => G.all (fun b =>
    let comp := ((List.range E.n).map (fun c => a.g.getD (b.g.getD c 0) 0)).toArray
    G.any (fun w => w.g.extract 0 E.n == comp))) &&
  roots.all (· < E.n) &&
  (List.range E.n).all (fun c => G.any (fun w => roots.contains (w.g.getD c 0)))

/-- Strictly increasing, in range. -/
def sortedIn (n : Nat) : List Nat → Bool
  | [] => true
  | [a] => decide (a < n)
  | a :: b :: l => decide (a < b) && sortedIn n (b :: l)

/-- Equivariance of the class map under a DEM permutation `gr` paired with an E' permutation `ge`:
class-less columns go to class-less columns, a column of class k to a column of class ge[k]. -/
def equivOK (Rn ne : Nat) (cmap : Array Nat) (gr ge : Array Nat) : Bool :=
  (List.range Rn).all (fun c =>
    let k := cmap.getD c ne
    let k' := cmap.getD (gr.getD c 0) ne
    if k < ne then k' == ge.getD k 0 else decide (ne ≤ k'))

/-- DEM-symmetry pairing (blind-set form): one DEM witness per E' witness, each a symmetry of R (frozen `symOK`,
keys all 0) with an equivariant class map. -/
def symPairsOK (R E : Cols) (cmap : Array Nat) (GR G : List SymW) : Bool :=
  GR.length == G.length &&
  (GR.zip G).all (fun p => symOK R false (Array.replicate R.n 0) p.1 && equivOK R.n E.n cmap p.1.g p.2.g)

/-- Everything except the traces. -/
def planOK (R E : Cols) (cmap : Array Nat) (span byCls : Array (List Nat)) (keys roots : Array Nat) (G : List SymW)
    (list : List (List Nat)) : Bool :=
  projOK R E cmap span && byClsOK R.n E.n cmap byCls && groupOK E keys roots G && list.all (sortedIn E.n)

end Exec
end TwoLevel
end CDCert
