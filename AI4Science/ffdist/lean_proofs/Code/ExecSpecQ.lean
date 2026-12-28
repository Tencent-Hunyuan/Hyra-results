/-
Code/ExecSpecQ.lean — STATEMENTS (v2-b: node1qq takes the column-support arrays `mkQPre (ofCols E)`): executable refinement and composition of the
code-distance search WITH the quotient leaf. Definitions and `Stmt_*` only.
Q6Q, Q7Q, Q9Q, Q10Q are v1's Q6, Q7, Q9, Q10 (Code/ExecSpec.lean e6eeab0c, unchanged and still frozen) with
node1q / prepass1q / task1q / node1qOK replaced by node1qq / prepass1qq / task1qq (Code/ExecQQ.lean) / node1QOK
(Code/SpecQ.lean). Everything else (decode, certOf, grpOf, basisOK, colOK, sideOK, cssOK, groupQOK, grp3A, mem3A,
grpIdA, memIdA, Rep1, RepSnap, gArr, permsOf, listSet) is v1's / TwoLevel's, imported unchanged. Final claims:
`(decode I).PauliDistGt W`, as in v1.
-/
import Code.ExecSpec
import Code.SpecQ
import Code.ExecQQ

open Matrix

namespace CDCert
namespace Code
open CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code.Exec CDCert.Fast

/-- **Q6Q (L1q node refinement, with task cuts).** As TwoLevel X1, for `node1qq` / `node1QOK` with the group map of
a consistent (`memOK`) group table. -/
def Stmt_l1qqNodeExec : Prop :=
  ∀ (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)
    (grp : Array ℕ) (mem : Array (List ℕ)) (fuel : ℕ) (sel avail : Finset (Fin E.n)) (st st' : St1),
    E.WF → memOK E.n grp mem = true → (∀ w ∈ G, permOK E.n w.g w.gi = true) → Disjoint sel avail → sel.Nonempty →
    Rep1 E sel avail st →
    node1qq (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK grp mem (mkQPre (ofCols E)) fuel st = some st' →
    (∀ s ∈ st'.cuts, ∀ sel' avail', RepSnap E sel' avail' s → Disjoint sel' avail' → sel'.Nonempty →
      ∃ t, node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel' avail' t) →
    ∃ t, node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel avail t

/-- **Q7Q (task-cut snapshots are genuine states).** -/
def Stmt_cutRepQQ : Prop :=
  ∀ (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)
    (grp : Array ℕ) (mem : Array (List ℕ)) (fuel : ℕ) (sel avail : Finset (Fin E.n)) (st st' : St1),
    E.WF → memOK E.n grp mem = true → Disjoint sel avail → sel.Nonempty → Rep1 E sel avail st →
    node1qq (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK grp mem (mkQPre (ofCols E)) fuel st = some st' →
    ∀ s ∈ st'.cuts, s ∈ st.cuts ∨ ∃ sel' avail', RepSnap E sel' avail' s ∧ Disjoint sel' avail' ∧ sel'.Nonempty

/-- **Q9Q (code distance, executable composition; the final claim for non-CSS codes).** The executed basis check;
the search matrix is the instance's 3n-column matrix; the listed symmetries pass the group check with the qubit
groups; for every orbit root, an accepted qubit-exclusive prepass (empty list) whose every task cut is backed by an
accepted task: then d > W for the code the instance denotes. -/
def Stmt_execCodeQ : Prop :=
  ∀ (I : Inst) (B : CertB) (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (pre : ℕ → ByteArray)
    (fuel : ℕ),
    basisOK I B = true → colOK I E = true → groupQOK E keys roots G (grp3A E.n) (mem3A E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr G) [] (pre i) (grp3A E.n) (mem3A E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) [] data (grp3A E.n) (mem3A E.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q10Q (CSS composition).** The executed basis check and CSS shape; two one-sided search matrices (X columns,
Z columns) checked against the instance; each side searched with the injective groups (= TwoLevel's L1 rules):
then d > W. -/
def Stmt_execCSSQ : Prop :=
  ∀ (I : Inst) (B : CertB) (EX EZ : Cols) (W : ℕ) (kX rX kZ rZ : Array ℕ) (GX GZ : List SymW)
    (preX preZ : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → cssOK I = true → sideOK I false EX = true → sideOK I true EZ = true →
    groupQOK EX kX rX GX (grpIdA EX.n) (memIdA EX.n) = true → groupQOK EZ kZ rZ GZ (grpIdA EZ.n) (memIdA EZ.n) = true →
    (∀ i < rX.size, ∃ st,
      prepass1qq (ofCols EX) W (gArr GX) [] (preX i) (grpIdA EX.n) (memIdA EX.n) kX (rX.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols EX) W (gArr GX) [] data (grpIdA EX.n) (memIdA EX.n) s fuel = true) →
    (∀ i < rZ.size, ∃ st,
      prepass1qq (ofCols EZ) W (gArr GZ) [] (preZ i) (grpIdA EZ.n) (memIdA EZ.n) kZ (rZ.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols EZ) W (gArr GZ) [] data (grpIdA EZ.n) (memIdA EZ.n) s fuel = true) →
    (decode I).PauliDistGt W

end Code
end CDCert
