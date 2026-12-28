/-
Code/ExecQFast.lean — fast executable L1q search and setup checks for the code checker (Mathlib-free, total), v1.
Target: the frozen v1 Code/ExecQ.lean 8ad13785. Paired with Code/ExecQFastSpec.lean.

`ExecQF.node1q` / `kids1q` are the frozen `Exec.node1q` / `kids1q` with these local replacements, all else verbatim:
 1–4. as TwoLevel/ExecFastCore (frozen 071c02e7): `wipeB` for `wipeX`, `packP` for `pack1`, `nodupN`, fast decoders;
 5. lazy logical mask: children use `selL` / `deselL` (= `sel1` / `desel1` without the logical-mask xor); the mask is
 rebuilt where it is read (Z, E, task cut X) as `logmOf M b0 (newest columns)`, where b0 and w0 are the logical
 mask and the chosen length of the state the search started from (`chosen` is a stack: the newest columns are its
 first `length − w0` entries).
`parityF` (parity by 62-bit chunks, the frozen `parityN` on each chunk) replaces `parityN` in verbatim copies of the
setup checks `basisOK`, `matOK`, `colOK`, `sideOK`.
-/
import Code.ExecQ
import TwoLevel.ExecFastCore

namespace CDCert
namespace Code
namespace ExecQF
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF CDCert.Code.Exec

/-! ## Chunked parity and the setup checks -/

/-- Parity by 62-bit chunks; fuel v + 1 is never exhausted (v strictly decreases). -/
def parityC : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, v => if v = 0 then false else parityN (v % 4611686018427387904) != parityC f (v / 4611686018427387904)

def parityF (v : Nat) : Bool := parityC (v + 1) v

def symBF (P Q : PB) : Bool := parityF ((P.x &&& Q.z) ^^^ (P.z &&& Q.x))

/-- Verbatim `cRow` with `symBF`. -/
def cRowF (I : Inst) (B : CertB) (j : Nat) : Nat :=
  (List.range (I.gens.size + I.logs.size)).foldl
    (fun acc w => if symBF (B.v.getD j pb0) (rowB I w) then acc ||| 2 ^ w else acc) 0

/-- Verbatim `basisOK` with `symBF`, `cRowF`, `parityF`. -/
def basisOKF (I : Inst) (B : CertB) : Bool :=
  let m := I.gens.size
  let l := I.logs.size
  let s := B.v.size
  let cr := (List.range s).map (cRowF I B) |>.toArray
  let yc := (List.range s).map (yCol I B) |>.toArray
  I.wf &&
  (List.range m).all (fun a => (List.range m).all (fun b => !symBF (I.gens.getD a pb0) (I.gens.getD b pb0))) &&
  (List.range l).all (fun j => (List.range m).all (fun a => !symBF (I.logs.getD j pb0) (I.gens.getD a pb0))) &&
  B.U.size == B.u.size &&
  (List.range B.u.size).all (fun k => decide (xorSel I.gens (B.U.getD k 0) = B.u.getD k pb0)) &&
  B.al.size == 2 * I.n && B.be.size == 2 * I.n &&
  (List.range (2 * I.n)).all (fun t =>
    decide (xorB (xorSel B.u (B.al.getD t 0)) (xorSel B.v (B.be.getD t 0)) = unitB I.n t)) &&
  B.Y.size == m + l &&
  (List.range s).all (fun j => (List.range s).all (fun j' => parityF (cr.getD j 0 &&& yc.getD j' 0) == (j == j')))

/-- Verbatim `matOK` with `symBF`. -/
def matOKF (I : Inst) (ncol : Nat) (col : Nat → PB) (E : Cols) : Bool :=
  I.wf && decide E.WF && E.n == ncol && E.m == I.gens.size && E.k == I.logs.size &&
  (List.range E.n).all (fun c =>
    E.supp.getD c [] == (List.range E.m).filter (fun a => symBF (col c) (I.gens.getD a pb0)) &&
    E.lab.getD c [] == (List.range E.k).filter (fun j => symBF (col c) (I.logs.getD j pb0)))

def colOKF (I : Inst) (E : Cols) : Bool := matOKF I (3 * I.n) colB E

def sideOKF (I : Inst) (b : Bool) (E : Cols) : Bool := matOKF I I.n (fun q => unitB I.n (if b then q + I.n else q)) E

/-! ## Lazy logical mask -/

/-- `sel1` without the logical-mask update. -/
def selL (M : Mx) (c : Nat) (st : St1) : St1 :=
  match st with
  | ⟨avail, synd, seen, odd, logm, chosen, pos, nodes, cuts⟩ =>
    let (synd, odd) := flipDets (M.supp.getD c []) synd odd
    ⟨avail.set! c 0, synd, seen, odd, logm, c :: chosen, pos, nodes, cuts⟩

/-- `desel1` without the logical-mask update. -/
def deselL (M : Mx) (c : Nat) (st : St1) : St1 :=
  match st with
  | ⟨avail, synd, seen, odd, logm, chosen, pos, nodes, cuts⟩ =>
    let (synd, odd) := flipDets (M.supp.getD c []) synd odd
    ⟨avail, synd, seen, odd, logm, chosen.tail, pos, nodes, cuts⟩

/-- b ⊕ the logical masks of the listed columns. -/
def logmOf (M : Mx) (b : Nat) : List Nat → Nat
  | [] => b
  | c :: cs => logmOf M (b ^^^ M.lab.getD c 0) cs

/-! ## The L1q node -/

section L1Q
variable (P : Pre) (M : Mx) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
  (cutsOK : Bool) (grp : Array Nat) (mem : Array (List Nat)) (b0 w0 : Nat)

mutual
def node1q (fuel : Nat) (st0 : St1) : Option St1 :=
  let st := bump1 st0
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    let w := st.chosen.length
    if t = 66 then -- 'B'
      match rdvF data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 then
          let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kids1q f choices (setPos1 p2 st) with
            | none => none
            | some st' => some (restore1 choices st')
        else none
    else if t = 69 then -- 'E'
      match rdvF data p1 with
      | none => none
      | some (g, p2) =>
        if st.odd == 0 && logmOf M b0 (st.chosen.take (w - w0)) != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) st.chosen) then some (setPos1 p2 st) else none
    else if t = 90 then -- 'Z'
      if st.odd == 0 && logmOf M b0 (st.chosen.take (w - w0)) == 0 then some (setPos1 p1 st) else none
    else if t = 87 then -- 'W'
      if decide (st.odd > 0) && decide (W ≤ w) then some (setPos1 p1 st) else none
    else if t = 75 then -- 'K'
      match rdvF data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some (setPos1 p2 st) else none
    else if t = 80 then -- 'P'
      match rdListF data p1 with
      | none => none
      | some (ds, p2) =>
        if decide (W - w < ds.length) && nodupN ds && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
        then (if packP P st.avail ds then some (setPos1 p2 st) else none) else none
    else if t = 83 then -- 'S'
      match rdListF data p1 with
      | none => none
      | some (ds, p2) => match rdvF data p2 with
        | none => none
        | some (ns, p3) => match rdPairsAcc data ns p3 [] with
          | none => none
          | some (steps, p4) => match rdvF data p4 with
            | none => none
            | some (td, p5) =>
              if decide (ds.length = W - w) && decide (0 < ds.length) && nodupN ds &&
                  ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) && wipeB P M st ds steps td
              then (if packP P st.avail ds then some (setPos1 p5 st) else none) else none
    else if t = 88 then -- 'X' (task cut)
      if cutsOK then
        some { setPos1 p1 st with cuts := ⟨st.avail, st.synd, st.odd, logmOf M b0 (st.chosen.take (w - w0)), st.chosen⟩ :: st.cuts }
      else none
    else none
  else none
termination_by (fuel, 0)

def kids1q (fuel : Nat) : List Nat → St1 → Option St1
  | [], st => some st
  | c :: cs, st =>
    let others := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c && st.avail.get! c' == 1)
    match node1q fuel (hideCols others (selL M c st)) with
    | none => none
    | some st' => kids1q fuel cs (deselL M c (restore1 others st'))
termination_by l => (fuel, l.length + 1)
end
end L1Q

/-- The prepass of root r (as the frozen `prepass1q`; the root state is the frozen `rootSt1q`). -/
def prepass1q (P : Pre) (M : Mx) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
    (grp : Array Nat) (mem : Array (List Nat)) (keys : Array Nat) (r : Nat) (fuel : Nat) : Option St1 :=
  let st0 := rootSt1q M grp keys r
  match node1q P M W G list data true grp mem st0.logm st0.chosen.length fuel st0 with
  | none => none
  | some st => if st.pos == data.size then some st else none

/-- A task resumed from its cut snapshot (as the frozen `task1q`). -/
def task1q (P : Pre) (M : Mx) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
    (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat) : Bool :=
  match node1q P M W G list data false grp mem s.logm s.chosen.length fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
  | none => false
  | some st => st.pos == data.size

end ExecQF
end Code
end CDCert
