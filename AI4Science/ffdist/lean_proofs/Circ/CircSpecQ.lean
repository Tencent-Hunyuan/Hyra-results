/-
Circ/CircSpecQ.lean — Pinned formal statements: the quotient leaf Q in the CIRCUIT
checkers. Definitions-free: `Stmt_*` propositions only.

Every executable function below is frozen and unchanged:
- the v2-b Q search `prepass1qq` / `task1qq`, `groupQOK`, `grpIdA`, `memIdA` (`Code/ExecQQ.lean`, `Code/ExecQ.lean`);
- `transferOK` (cdcert CoreAll), `planOK`, `l2OK`, `symPairsOK`, `imageSorted`, `gArr` (twolevel ExecCore / ExecSpec);
- `genQOKF` (group cert, Group/GenFastCore b40da809, proved: GenFastSpec SF3).
The claims are the frozen CDCert `DistGt` of the circuit matrices, as in TwoLevel X6 / X7 / X8 and cdcert S9 / S10.
The search runs with the IDENTITY qubit groups (grpIdA / memIdA, as in the frozen CSS-sector statement Q10Q), so the
group-exclusive child rule is the plain TwoLevel L1 rule and every set is group-simple.
-/
import TwoLevel.ExecSpec
import Code.ExecSpecQ
import Group.GenFastCore

namespace CDCert
namespace Circ
open CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code CDCert.Code.Exec CDCert.Fast

/-! ## (a) Single level: the search runs on the (reduced) circuit matrix R itself, empty list -/

/-- **CQ1 (single-level circuit, explicit symmetry group).** R well formed; the listed symmetries pass the frozen
group check with identity groups; for every orbit root, an accepted v2-b prepass (empty list) whose every task cut is
backed by an accepted task: then `d(R) > W`. -/
def Stmt_execCircuitQ : Prop :=
  ∀ (R : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (pre : ℕ → ByteArray) (fuel : ℕ),
    decide R.WF = true →
    groupQOK R keys roots G (grpIdA R.n) (memIdA R.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols R) W (gArr G) [] (pre i) (grpIdA R.n) (memIdA R.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols R) W (gArr G) [] data (grpIdA R.n) (memIdA R.n) s fuel = true) →
    R.toMat.DistGt W

/-- **CQ2 (single-level circuit, from the full DEM).** As CQ1, with a checked transfer from `F` to `R` (as X7 / S10). -/
def Stmt_execCircuitQFull : Prop :=
  ∀ (F R : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G : List SymW)
    (pre : ℕ → ByteArray) (fuel : ℕ),
    transferOK F R kappa P A N = true →
    decide R.WF = true →
    groupQOK R keys roots G (grpIdA R.n) (memIdA R.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols R) W (gArr G) [] (pre i) (grpIdA R.n) (memIdA R.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols R) W (gArr G) [] data (grpIdA R.n) (memIdA R.n) s fuel = true) →
    F.toMat.DistGt W

/-- **CQ1g (single-level circuit, generator certificate).** As CQ1 with the proved fast generator check `genQOKF`
(each witness checked by symOK, one word per column reaching a root) instead of a closed group. A cdcert-style
witness list whose `checkPlan` cover holds is such a certificate with words of length 1. -/
def Stmt_execCircuitQGen : Prop :=
  ∀ (R : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ)) (pre : ℕ → ByteArray)
    (fuel : ℕ),
    decide R.WF = true →
    CDCert.Group.genQOKF R keys roots gens words (grpIdA R.n) (memIdA R.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols R) W (gArr gens) [] (pre i) (grpIdA R.n) (memIdA R.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols R) W (gArr gens) [] data (grpIdA R.n) (memIdA R.n) s fuel = true) →
    R.toMat.DistGt W

/-- **CQ2g (CQ1g from the full DEM).** -/
def Stmt_execCircuitQGenFull : Prop :=
  ∀ (F R : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW)
    (words : Array (List ℕ)) (pre : ℕ → ByteArray) (fuel : ℕ),
    transferOK F R kappa P A N = true →
    decide R.WF = true →
    CDCert.Group.genQOKF R keys roots gens words (grpIdA R.n) (memIdA R.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols R) W (gArr gens) [] (pre i) (grpIdA R.n) (memIdA R.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols R) W (gArr gens) [] data (grpIdA R.n) (memIdA R.n) s fuel = true) →
    F.toMat.DistGt W

/-! ## (b) Two level: X6 / X7 / X8 with the v2-b Q search at Level 1 on E (list non-empty); Level 2 unchanged -/

/-- **X6Q.** Frozen X6 (`Stmt_execTwoLevel`) with the Level-1 search `prepass1` / `task1` replaced by the v2-b Q search
`prepass1qq` / `task1qq` with identity groups, and the E' group also checked by `groupQOK` (its group part is the
same `groupOK` that `planOK` runs). -/
def Stmt_execTwoLevelQ : Prop :=
  ∀ (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G : List SymW)
    (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ),
    planOK R E cmap span byCls keys roots G list = true →
    groupQOK E keys roots G (grpIdA E.n) (memIdA E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr G) list (pre i) (grpIdA E.n) (memIdA E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) list data (grpIdA E.n) (memIdA E.n) s fuel = true) →
    (∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) →
    R.toMat.DistGt W

/-- **X7Q.** X6Q with a checked transfer from the full DEM `F` (frozen X7's extra hypothesis). -/
def Stmt_execTwoLevelQFull : Prop :=
  ∀ (F R E : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray)
    (fuel : ℕ),
    transferOK F R kappa P A N = true →
    planOK R E cmap span byCls keys roots G list = true →
    groupQOK E keys roots G (grpIdA E.n) (memIdA E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr G) list (pre i) (grpIdA E.n) (memIdA E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) list data (grpIdA E.n) (memIdA E.n) s fuel = true) →
    (∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) →
    F.toMat.DistGt W

/-- **X8Q.** Frozen X8 (`Stmt_execTwoLevelSym`, DEM-symmetry form) with the same Level-1 replacement. -/
def Stmt_execTwoLevelQSym : Prop :=
  ∀ (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G GR : List SymW)
    (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ),
    planOK R E cmap span byCls keys roots G list = true →
    symPairsOK R E cmap GR G = true →
    groupQOK E keys roots G (grpIdA E.n) (memIdA E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr G) list (pre i) (grpIdA E.n) (memIdA E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) list data (grpIdA E.n) (memIdA E.n) s fuel = true) →
    (∀ l ∈ list, l2OK (ofCols R) cmap byCls E.n l W (l2 l) fuel = true) →
    R.toMat.DistGt W

end Circ
end CDCert
