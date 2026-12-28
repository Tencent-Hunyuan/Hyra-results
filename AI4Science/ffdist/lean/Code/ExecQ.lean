/-
Code/ExecQ.lean — executable core for Lean-checked stabilizer code distances (Mathlib-free, total, fuel-bounded).
Paired with Code/ExecSpec.lean (statements only), before any
proof. Reuses the frozen TwoLevel ExecCore v2 unchanged (St1, sel1, desel1, restore1, pack1, incOf, wipeX, rdv, ...;
`Cols`, `Mx`, `ofCols`, `SymW`, `groupOK`): the only new search code is the qubit-exclusive child step `kids1q`.

Inputs:
 Inst — the parsed instance: n qubits, generators and claimed logicals as bitmasks (bit i = qubit i);
 CertB — the untrusted completeness certificate (Code/Spec.lean `BasisCert`, as bitmasks);
 Cols — the column matrix the search runs on; `colOK` / `sideOK` check it column by column against the instance.
L1q trace records: exactly TwoLevel's L1 records (B d | E g | Z | W | K d | P n d.. | S n d.. ns (d i)^ns td | X).
-/
import TwoLevel.ExecCore

namespace CDCert
namespace Code
namespace Exec
open CDCert.TwoLevel.Exec CDCert.Fast

/-! ## Paulis as bitmasks -/

structure PB where
  x : Nat
  z : Nat
deriving DecidableEq, Inhabited

def pb0 : PB := ⟨0, 0⟩

/-- Parity of the number of 1 bits (fuel v + 1 is never exhausted: v halves). -/
def parityAux : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, v => if v = 0 then false else (v % 2 == 1) != parityAux f (v / 2)

def parityN (v : Nat) : Bool := parityAux (v + 1) v

/-- Symplectic product (true = anticommute). -/
def symB (P Q : PB) : Bool := parityN ((P.x &&& Q.z) ^^^ (P.z &&& Q.x))

def xorB (P Q : PB) : PB := ⟨P.x ^^^ Q.x, P.z ^^^ Q.z⟩

/-- XOR of the rows selected by the bits of `mask` (indices ≥ rows.size are ignored). -/
def xorSel (rows : Array PB) (mask : Nat) : PB :=
  (List.range rows.size).foldl (fun acc i => if mask.testBit i then xorB acc (rows.getD i pb0) else acc) pb0

/-! ## Instance, certificate, basis check -/

structure Inst where
  n : Nat
  gens : Array PB
  logs : Array PB

/-- Masks within n qubits. -/
def Inst.wf (I : Inst) : Bool :=
  (I.gens.toList ++ I.logs.toList).all (fun P => decide (P.x < 2 ^ I.n) && decide (P.z < 2 ^ I.n))

/-- Unit Pauli t < 2n: X_t for t < n, Z_(t-n) otherwise. -/
def unitB (n t : Nat) : PB := if t < n then ⟨2 ^ t, 0⟩ else ⟨0, 2 ^ (t - n)⟩

/-- Rows of S ∪ Lg: w < m is generator w, otherwise logical w - m. -/
def rowB (I : Inst) (w : Nat) : PB :=
  if w < I.gens.size then I.gens.getD w pb0 else I.logs.getD (w - I.gens.size) pb0

structure CertB where
  u : Array PB
  U : Array Nat     -- U[k]: bitmask over the generators, u[k] = XOR of those generators
  v : Array PB
  al : Array Nat    -- al[t]: bitmask over u, for t < 2n
  be : Array Nat    -- be[t]: bitmask over v
  Y : Array Nat     -- Y[w]: bitmask over j' < v.size, for w < m + l

/-- C[j] as a bitmask over w: bit w = symp(v_j, row w). -/
def cRow (I : Inst) (B : CertB) (j : Nat) : Nat :=
  (List.range (I.gens.size + I.logs.size)).foldl
    (fun acc w => if symB (B.v.getD j pb0) (rowB I w) then acc ||| 2 ^ w else acc) 0

/-- Column j' of Y as a bitmask over w. -/
def yCol (I : Inst) (B : CertB) (j' : Nat) : Nat :=
  (List.range (I.gens.size + I.logs.size)).foldl
    (fun acc w => if (B.Y.getD w 0).testBit j' then acc ||| 2 ^ w else acc) 0

/-- The executed logical-basis check : (c) generators commute, (a) logicals in N(S),
and the completeness certificate (u = U·S; unit Paulis decomposed over u ∪ v; C·Y = I). -/
def basisOK (I : Inst) (B : CertB) : Bool :=
  let m := I.gens.size
  let l := I.logs.size
  let s := B.v.size
  let cr := (List.range s).map (cRow I B) |>.toArray
  let yc := (List.range s).map (yCol I B) |>.toArray
  I.wf &&
  (List.range m).all (fun a => (List.range m).all (fun b => !symB (I.gens.getD a pb0) (I.gens.getD b pb0))) &&
  (List.range l).all (fun j => (List.range m).all (fun a => !symB (I.logs.getD j pb0) (I.gens.getD a pb0))) &&
  B.U.size == B.u.size &&
  (List.range B.u.size).all (fun k => decide (xorSel I.gens (B.U.getD k 0) = B.u.getD k pb0)) &&
  B.al.size == 2 * I.n && B.be.size == 2 * I.n &&
  (List.range (2 * I.n)).all (fun t =>
    decide (xorB (xorSel B.u (B.al.getD t 0)) (xorSel B.v (B.be.getD t 0)) = unitB I.n t)) &&
  B.Y.size == m + l &&
  (List.range s).all (fun j => (List.range s).all (fun j' => parityN (cr.getD j 0 &&& yc.getD j' 0) == (j == j')))

/-! ## Column matrices built from the instance -/

/-- Column c = 3q + t of the 3n-column matrix: X_q (t = 0), Y_q (t = 1), Z_q (t = 2). -/
def colB (c : Nat) : PB :=
  ⟨if c % 3 ≠ 2 then 2 ^ (c / 3) else 0, if c % 3 ≠ 0 then 2 ^ (c / 3) else 0⟩

/-- The search matrix E is the instance's column matrix for the column Paulis `col`, column by column. -/
def matOK (I : Inst) (ncol : Nat) (col : Nat → PB) (E : Cols) : Bool :=
  I.wf && decide E.WF && E.n == ncol && E.m == I.gens.size && E.k == I.logs.size &&
  (List.range E.n).all (fun c =>
    E.supp.getD c [] == (List.range E.m).filter (fun a => symB (col c) (I.gens.getD a pb0)) &&
    E.lab.getD c [] == (List.range E.k).filter (fun j => symB (col c) (I.logs.getD j pb0)))

/-- 3n-column matrix check. -/
def colOK (I : Inst) (E : Cols) : Bool := matOK I (3 * I.n) colB E

/-- One-sided (CSS) matrix check: columns X_q (b = false) or Z_q (b = true). -/
def sideOK (I : Inst) (b : Bool) (E : Cols) : Bool := matOK I I.n (fun q => unitB I.n (if b then q + I.n else q)) E

/-- Every generator is pure X or pure Z. -/
def cssOK (I : Inst) : Bool := I.gens.all (fun P => P.x == 0 || P.z == 0)

/-- Upper-bound witness: commutes with every generator, anticommutes with some claimed logical. -/
def witnessOK (I : Inst) (P : PB) : Bool :=
  I.wf && decide (P.x < 2 ^ I.n) && decide (P.z < 2 ^ I.n) &&
  I.gens.all (fun g => !symB P g) && I.logs.any (fun L => symB P L)

/-! ## Column groups -/

/-- Group map consistency: mem[g] lists exactly the columns c < n with grp[c] = g (each once). -/
def memOK (n : Nat) (grp : Array Nat) (mem : Array (List Nat)) : Bool :=
  grp.size == n &&
  (List.range n).all (fun c => decide (grp.getD c 0 < mem.size) && (mem.getD (grp.getD c 0) []).contains c) &&
  (List.range mem.size).all (fun g => (mem.getD g []).Nodup && (mem.getD g []).all (fun c => decide (c < n) && grp.getD c 0 == g))

/-- The 3n-column groups (qubit of column c) and the injective groups (CSS sides). -/
def grp3A (n : Nat) : Array Nat := (List.range n).map (· / 3) |>.toArray
def mem3A (n : Nat) : Array (List Nat) := (List.range ((n + 2) / 3)).map (fun q => [3 * q, 3 * q + 1, 3 * q + 2].filter (· < n)) |>.toArray
def grpIdA (n : Nat) : Array Nat := (List.range n).toArray
def memIdA (n : Nat) : Array (List Nat) := (List.range n).map (fun c => [c]) |>.toArray

/-- The listed symmetries (TwoLevel `groupOK`) map groups onto groups: every member of c's group goes into the
group of g(c), and the two groups have the same size. -/
def groupQOK (E : Cols) (keys roots : Array Nat) (G : List SymW) (grp : Array Nat) (mem : Array (List Nat)) : Bool :=
  groupOK E keys roots G && memOK E.n grp mem &&
  G.all (fun w => (List.range E.n).all (fun c =>
    let gc := grp.getD (w.g.getD c 0) 0
    (mem.getD (grp.getD c 0) []).all (fun c' => grp.getD (w.g.getD c' 0) 0 == gc) &&
    (mem.getD (grp.getD c 0) []).length == (mem.getD gc []).length))

/-! ## The qubit-exclusive L1 search -/

def hideCols : List Nat → St1 → St1
  | [], st => st
  | c :: cs, st => hideCols cs { st with avail := st.avail.set! c 0 }

section L1Q
variable (M : Mx) (inc : ByteArray) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
  (cutsOK : Bool) (grp : Array Nat) (mem : Array (List Nat))

mutual
/-- One L1q node: TwoLevel's `node1`, except that the branch children use `kids1q`. -/
def node1q (fuel : Nat) (st0 : St1) : Option St1 :=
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
          | f + 1 => match kids1q f choices (setPos1 p2 st) with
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

/-- Children: column c is selected, and the other still-available columns of c's group are hidden for the
child's subtree only; afterwards they are restored and c stays excluded (sibling exclusion). -/
def kids1q (fuel : Nat) : List Nat → St1 → Option St1
  | [], st => some st
  | c :: cs, st =>
    let others := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c && st.avail.get! c' == 1)
    match node1q fuel (hideCols others (sel1 M c st)) with
    | none => none
    | some st' => kids1q fuel cs (desel1 M c (restore1 others st'))
termination_by l => (fuel, l.length + 1)
end

/-- Root state of orbit root r: available = {c ≠ r : key r ≤ key c, grp c ≠ grp r}, r selected. -/
def rootSt1q (keys : Array Nat) (r : Nat) : St1 :=
  let avail := ByteArray.mk (Array.ofFn (fun c : Fin M.n =>
    if c.val ≠ r && keys.getD r 0 ≤ keys.getD c.val 0 && grp.getD c.val 0 != grp.getD r 0 then (1 : UInt8) else 0))
  sel1 M r ⟨avail, ByteArray.mk (Array.replicate M.m 0), ByteArray.mk (Array.replicate M.n 0), 0, 0, [], 0, 0, []⟩

/-- The prepass of root r: accepted record stream, exactly consumed. -/
def prepass1q (keys : Array Nat) (r : Nat) (fuel : Nat) : Option St1 :=
  match node1q M (incOf M) W G list data true grp mem fuel (rootSt1q M grp keys r) with
  | none => none
  | some st => if st.pos == data.size then some st else none

/-- A task resumed from its cut snapshot: accepted, exactly consumed, no cuts. -/
def task1q (s : Snap) (fuel : Nat) : Bool :=
  match node1q M (incOf M) W G list data false grp mem fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
  | none => false
  | some st => st.pos == data.size
end L1Q

end Exec
end Code
end CDCert
