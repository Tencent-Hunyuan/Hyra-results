/-
Code/ExecSpec.lean — Pinned formal statements: executable refinement and composition for
Lean-checked stabilizer code distances. Definitions and `Stmt_*` propositions only; nothing is
proved here. Semantics: Code/Spec.lean, CDCert/Spec.lean, and TwoLevel/Spec.lean. Executables:
Code/ExecQ.lean on top of TwoLevel/ExecCore.lean.
Final claims: Q8 / Q9 conclude `(decode I).PauliDistGt W` for the instance `I` read by the parser.
-/
import Code.Spec
import Code.ExecQ
import TwoLevel.ExecSpec

open Matrix

namespace CDCert
namespace Code
open CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code.Exec CDCert.Fast

/-! ## Linking executable data to the semantic objects -/

/-- Bit i of a mask as an element of ZMod 2. -/
def bit (v i : ℕ) : ZMod 2 := if v.testBit i then 1 else 0

/-- The Pauli a bitmask pair denotes on n qubits (bits ≥ n are ignored; `Inst.wf` excludes them). -/
def toP (n : ℕ) (P : PB) : Pauli n := (fun i => bit P.x i.val, fun i => bit P.z i.val)

/-- The stabilizer code the parsed instance denotes. -/
def decode (I : Inst) : StabCode :=
  ⟨I.n, I.gens.size, I.logs.size, fun a => toP I.n (I.gens.getD a.val pb0), fun j => toP I.n (I.logs.getD j.val pb0)⟩

/-- Index of a row of S ∪ Lg in the executable's numbering (generators first). -/
def wIdx {m l : ℕ} : Fin m ⊕ Fin l → ℕ
  | .inl a => a.val
  | .inr j => m + j.val

/-- The certificate the executable data denotes (unit t = i for X_i, n + i for Z_i). -/
def certOf (I : Inst) (B : CertB) : BasisCert (decode I) :=
  ⟨B.u.size, B.v.size,
   fun k => toP I.n (B.u.getD k.val pb0),
   fun k a => bit (B.U.getD k.val 0) a.val,
   fun j => toP I.n (B.v.getD j.val pb0),
   fun i b k => bit (B.al.getD (if b then I.n + i.val else i.val) 0) k.val,
   fun i b j => bit (B.be.getD (if b then I.n + i.val else i.val) 0) j.val,
   fun w j' => bit (B.Y.getD (wIdx w) 0) j'.val⟩

/-- The column group map an array denotes. -/
def grpOf (n : ℕ) (grp : Array ℕ) : Fin n → ℕ := fun c => grp.getD c.val 0

/-- Pauli weight of a bitmask pair on n qubits (reported with a witness). -/
def pwtB (n : ℕ) (P : PB) : ℕ := ((List.range n).filter (fun i => P.x.testBit i || P.z.testBit i)).length

/-! ## Statements -/

/-- **Q1 (executed basis check).** basisOK gives (c), (a) and the certificate conditions, hence (K1) completeness. -/
def Stmt_basisExec : Prop :=
  ∀ (I : Inst) (B : CertB), basisOK I B = true →
    (decode I).Commuting ∧ (decode I).LogInN ∧ (certOf I B).OK

/-- **Q2 (the search matrix is the instance's 3n-column matrix).** -/
def Stmt_colExec : Prop :=
  ∀ (I : Inst) (E : Cols), colOK I E = true → E.toMat = (decode I).colMat

/-- **Q3 (one-sided matrices, CSS).** -/
def Stmt_sideExec : Prop :=
  ∀ (I : Inst) (b : Bool) (E : Cols), sideOK I b E = true → E.toMat = (decode I).sideMat b

/-- **Q4 (CSS shape).** -/
def Stmt_cssExec : Prop := ∀ (I : Inst), cssOK I = true → (decode I).IsCSS

/-- **Q5 (upper-bound witness, N5).** witnessOK gives InN and an anticommuting claimed logical (with LogInN
from Q1, K4 then gives P ∈ N(S) \ S), and pwtB is its Pauli weight. -/
def Stmt_witnessExec : Prop :=
  ∀ (I : Inst) (P : PB), witnessOK I P = true →
    (decode I).InN (toP I.n P) ∧ (∃ j, symp (toP I.n P) ((decode I).Lg j) ≠ 0) ∧ pwt (toP I.n P) = pwtB I.n P

/-- **Q6 (L1q node refinement, with task cuts).** As TwoLevel X1, for `node1q` / `node1qOK` with the group map of
a consistent (`memOK`) group table. -/
def Stmt_l1qNodeExec : Prop :=
  ∀ (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)
    (grp : Array ℕ) (mem : Array (List ℕ)) (fuel : ℕ) (sel avail : Finset (Fin E.n)) (st st' : St1),
    E.WF → memOK E.n grp mem = true → (∀ w ∈ G, permOK E.n w.g w.gi = true) → Disjoint sel avail → sel.Nonempty →
    Rep1 E sel avail st →
    node1q (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK grp mem fuel st = some st' →
    (∀ s ∈ st'.cuts, ∀ sel' avail', RepSnap E sel' avail' s → Disjoint sel' avail' → sel'.Nonempty →
      ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel' avail' t) →
    ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel avail t

/-- **Q7 (task-cut snapshots are genuine states).** -/
def Stmt_cutRepQ : Prop :=
  ∀ (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)
    (grp : Array ℕ) (mem : Array (List ℕ)) (fuel : ℕ) (sel avail : Finset (Fin E.n)) (st st' : St1),
    E.WF → memOK E.n grp mem = true → Disjoint sel avail → sel.Nonempty → Rep1 E sel avail st →
    node1q (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK grp mem fuel st = some st' →
    ∀ s ∈ st'.cuts, s ∈ st.cuts ∨ ∃ sel' avail', RepSnap E sel' avail' s ∧ Disjoint sel' avail' ∧ sel'.Nonempty

/-- **Q8 (group check).** As TwoLevel X5, plus group preservation . -/
def Stmt_groupQExec : Prop :=
  ∀ (E : Cols) (keys roots : Array ℕ) (G : List SymW) (grp : Array ℕ) (mem : Array (List ℕ)),
    E.WF → groupQOK E keys roots G grp mem = true →
    GroupQOK E.toMat (grpOf E.n grp) (permsOf E.n G) ∧
    (∀ g ∈ permsOf E.n G, ∀ c, keys.getD (g c).val 0 = keys.getD c.val 0) ∧
    (∀ c : Fin E.n, ∃ g ∈ permsOf E.n G, (g c).val ∈ roots.toList) ∧ (∀ r ∈ roots.toList, r < E.n)

/-- **Q9 (code distance, executable composition; the final claim for non-CSS codes).** The executed basis check;
the search matrix is the instance's 3n-column matrix; the listed symmetries pass the group check with the qubit
groups; for every orbit root, an accepted qubit-exclusive prepass (empty list) whose every task cut is backed by an
accepted task: then d > W for the code the instance denotes. -/
def Stmt_execCode : Prop :=
  ∀ (I : Inst) (B : CertB) (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (pre : ℕ → ByteArray)
    (fuel : ℕ),
    basisOK I B = true → colOK I E = true → groupQOK E keys roots G (grp3A E.n) (mem3A E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1q (ofCols E) W (gArr G) [] (pre i) (grp3A E.n) (mem3A E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols E) W (gArr G) [] data (grp3A E.n) (mem3A E.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q10 (CSS composition).** The executed basis check and CSS shape; two one-sided search matrices (X columns,
Z columns) checked against the instance; each side searched with the injective groups (= TwoLevel's L1 rules):
then d > W. -/
def Stmt_execCSS : Prop :=
  ∀ (I : Inst) (B : CertB) (EX EZ : Cols) (W : ℕ) (kX rX kZ rZ : Array ℕ) (GX GZ : List SymW)
    (preX preZ : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → cssOK I = true → sideOK I false EX = true → sideOK I true EZ = true →
    groupQOK EX kX rX GX (grpIdA EX.n) (memIdA EX.n) = true → groupQOK EZ kZ rZ GZ (grpIdA EZ.n) (memIdA EZ.n) = true →
    (∀ i < rX.size, ∃ st,
      prepass1q (ofCols EX) W (gArr GX) [] (preX i) (grpIdA EX.n) (memIdA EX.n) kX (rX.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols EX) W (gArr GX) [] data (grpIdA EX.n) (memIdA EX.n) s fuel = true) →
    (∀ i < rZ.size, ∃ st,
      prepass1q (ofCols EZ) W (gArr GZ) [] (preZ i) (grpIdA EZ.n) (memIdA EZ.n) kZ (rZ.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols EZ) W (gArr GZ) [] data (grpIdA EZ.n) (memIdA EZ.n) s fuel = true) →
    (decode I).PauliDistGt W

end Code
end CDCert
