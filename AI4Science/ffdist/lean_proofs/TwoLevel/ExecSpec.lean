/-
TwoLevel/ExecSpec.lean — Pinned formal statements v2 (node1 takes the incidence table `incOf M`; ExecCore v2) (refinement, plan, binding, task split, composition) for the two-level
executable core TwoLevel/ExecCore.lean.
Definitions and `Stmt_*` propositions only; nothing is proved here. The semantics is the frozen TwoLevel/Spec.lean
(32fa81f3: `node1OK`, `root2OK`, `Good2`, `GroupOK`, `ClassMap`, ...) and, for the final claim, the frozen
CDCert/Spec.lean `DistGt` via `Cols.toMat` (CDCert/Impl.lean).
-/
import TwoLevel.Spec
import TwoLevel.ExecCore
import CDCert.Impl
import CDCert.AllSound
import CDCert.FastSpec

open Matrix

namespace CDCert
namespace TwoLevel
open Exec Fast

/-! ## Linking executable data to the semantic objects -/

/-- The finset of the in-range entries of a column list. -/
def finsetOf (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter (fun c => c.val ∈ l)

/-- The skeleton list as a set of E' column sets. -/
def listSet (n : ℕ) (list : List (List ℕ)) : Finset (Finset (Fin n)) := (list.map (finsetOf n)).toFinset

/-- The permutation of a checked witness (identity if its arrays are not a permutation). -/
def permOf (n : ℕ) (w : SymW) : Equiv.Perm (Fin n) :=
  if h : permOK n w.g w.gi = true then toPerm w.g w.gi h else 1

def permsOf (n : ℕ) (G : List SymW) : List (Equiv.Perm (Fin n)) := G.map (permOf n)

/-- The executable's symmetry arrays (EMIT leaves index into these). -/
def gArr (G : List SymW) : Array (Array ℕ) := (G.map (·.g)).toArray

/-- The class map denoted by `cmap` (an entry ≥ E.n means "no class"). -/
def classOf (R E : Cols) (cmap : Array ℕ) : ClassMap R.toMat E.toMat :=
  ⟨fun c => if h : cmap.getD c.val E.n < E.n then some ⟨cmap.getD c.val E.n, h⟩ else none⟩

/-- **Representation invariant of the L1 state** for (sel, avail): FastSpec's `Rep` on the shared fields, and the
chosen list enumerates sel without repetition. -/
def Rep1 (E : Cols) (sel avail : Finset (Fin E.n)) (st : St1) : Prop :=
  Rep E sel avail ⟨st.avail, st.synd, st.seen, st.odd, st.logm, st.pos, st.nodes⟩ ∧
  st.chosen.Nodup ∧ ∀ c : ℕ, c ∈ st.chosen ↔ ∃ x ∈ sel, x.val = c

/-- A task-cut snapshot represents (sel, avail) when the state `task1` resumes from it does. -/
def RepSnap (E : Cols) (sel avail : Finset (Fin E.n)) (s : Snap) : Prop :=
  Rep1 E sel avail ⟨s.avail, s.synd, ByteArray.mk (Array.replicate E.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩

/-! ## Statements -/

/-- **X1 (L1 node refinement, with task cuts).** An accepted executable L1 node from a state representing
(sel, avail), every task cut of whose output is backed by an accepted semantic tree at the cut's (sel', avail'),
yields an accepted semantic tree (TwoLevelSpec `node1OK`) at (sel, avail). With `cutsOK = false` there are no
cuts and the hypothesis on them is vacuous. The listed witnesses must be permutations (EMIT applies their arrays). -/
def Stmt_l1NodeExec : Prop :=
  ∀ (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool) (fuel : ℕ)
    (sel avail : Finset (Fin E.n)) (st st' : St1),
    E.WF → (∀ w ∈ G, permOK E.n w.g w.gi = true) → Disjoint sel avail → sel.Nonempty → Rep1 E sel avail st →
    node1 (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK fuel st = some st' →
    (∀ s ∈ st'.cuts, ∀ sel' avail', RepSnap E sel' avail' s → Disjoint sel' avail' → sel'.Nonempty →
      ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel' avail' t) →
    ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel avail t

/-- **X2 (task-cut snapshots are genuine states).** Every snapshot an accepted node adds represents some
(sel', avail') with sel' nonempty and disjoint from avail'. -/
def Stmt_cutRep : Prop :=
  ∀ (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool) (fuel : ℕ)
    (sel avail : Finset (Fin E.n)) (st st' : St1),
    E.WF → Disjoint sel avail → sel.Nonempty → Rep1 E sel avail st →
    node1 (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK fuel st = some st' →
    ∀ s ∈ st'.cuts, s ∈ st.cuts ∨ ∃ sel' avail', RepSnap E sel' avail' s ∧ Disjoint sel' avail' ∧ sel'.Nonempty

/-- **X3 (L2 block refinement).** An accepted executable L2 block for y yields an accepted semantic L2 root
(TwoLevelSpec `root2OK`) for the class map `cmap` denotes. -/
def Stmt_l2Exec : Prop :=
  ∀ (R E : Cols) (cmap : Array ℕ) (byCls : Array (List ℕ)) (y : List ℕ) (W : ℕ) (data : ByteArray) (fuel : ℕ),
    R.WF → byClsOK R.n E.n cmap byCls = true → y.Nodup → (∀ k ∈ y, k < E.n) →
    l2OK (ofCols R) cmap byCls E.n y W data fuel = true →
    ∃ (k0 : Fin E.n) (kids : List Trace2), root2OK (classOf R E cmap) W (finsetOf E.n y) k0 kids

/-- **X4 (plan: projection).** The projection check gives the SPAN and logical-part hypotheses of T1/T8. -/
def Stmt_projExec : Prop :=
  ∀ (R E : Cols) (cmap : Array ℕ) (span : Array (List ℕ)),
    projOK R E cmap span = true →
    ∃ h : E.toMat.k = R.toMat.k, (classOf R E cmap).SpanOK ∧ (classOf R E cmap).LogOK h

/-- **X5 (plan: E' group, keys, root cover).** -/
def Stmt_groupExec : Prop :=
  ∀ (E : Cols) (keys roots : Array ℕ) (G : List SymW),
    E.WF → groupOK E keys roots G = true →
    GroupOK E.toMat (permsOf E.n G) ∧
    (∀ g ∈ permsOf E.n G, ∀ c, keys.getD (g c).val 0 = keys.getD c.val 0) ∧
    (∀ c : Fin E.n, ∃ g ∈ permsOf E.n G, (g c).val ∈ roots.toList) ∧ (∀ r ∈ roots.toList, r < E.n)

/-- **X6 (composition, executable form).** A passed plan; for every orbit root, an accepted prepass whose every
task cut is backed by an accepted task; and, for every list entry and every listed symmetry, an accepted L2 block
for the sorted image: then `d(R) > W` for the reduced DEM the matrix file denotes. -/
def Stmt_execTwoLevel : Prop :=
  ∀ (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G : List SymW)
    (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ),
    planOK R E cmap span byCls keys roots G list = true →
    (∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1 (ofCols E) W (gArr G) list data s fuel = true) →
    (∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) →
    R.toMat.DistGt W

/-- **X7 (composition from the full DEM).** As X6, with a checked transfer from the full DEM `F` to `R`. -/
def Stmt_execTwoLevelFull : Prop :=
  ∀ (F R E : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray)
    (fuel : ℕ),
    transferOK F R kappa P A N = true →
    planOK R E cmap span byCls keys roots G list = true →
    (∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1 (ofCols E) W (gArr G) list data s fuel = true) →
    (∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) →
    F.toMat.DistGt W

/-- **X8 (composition, DEM-symmetry form, for the blind set).** As X6, but each listed E' symmetry `G[i]` is paired
with a DEM witness `GR[i]` (checked by the frozen `symOK` on R, keys all 0) with an equivariant class map
(`symPairsOK`), and L2 blocks are needed only for the list entries themselves. -/
def Stmt_execTwoLevelSym : Prop :=
  ∀ (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G GR : List SymW)
    (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ),
    planOK R E cmap span byCls keys roots G list = true →
    symPairsOK R E cmap GR G = true →
    (∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1 (ofCols E) W (gArr G) list data s fuel = true) →
    (∀ l ∈ list, l2OK (ofCols R) cmap byCls E.n l W (l2 l) fuel = true) →
    R.toMat.DistGt W

end TwoLevel
end CDCert
