/-
Code/ExecQFastSpec.lean — statements for the fast code checker, v1 . Paired with
Code/ExecQFast.lean before any proof. Statements only; nothing is proved here.

Why these suffice: the frozen Code/ExecSpec (e6eeab0c) composition statements take `basisOK`, `colOK` / `sideOK`
(and `groupQOK`, unchanged) as hypotheses, and per root i `∃ st, prepass1q … = some st ∧ ∀ s ∈ st.cuts, ∃ data,
task1q … s fuel = true`. QF1 / QF2 give exactly these from the fast calls (same arguments; the prepass gives the SAME
cut list), and QF3 turns the fast setup checks into the frozen ones (and `symBF` into `symB`, for the glue's matrix
construction), so the frozen proofs are used unchanged. The glue
must pass `mkPre (ofCols E)` for the same E.
-/
import Code.ExecQFast

namespace CDCert
namespace Code
open CDCert.Fast CDCert.TwoLevel.Exec Exec

/-- **QF1 (fast task).** -/
def Stmt_fastTaskQ : Prop :=
  ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (grp : Array Nat)
    (mem : Array (List Nat)) (s : Snap) (fuel : Nat),
    E.WF →
    ExecQF.task1q (TwoLevel.ExecF.mkPre (ofCols E)) (ofCols E) W G list data grp mem s fuel = true →
    task1q (ofCols E) W G list data grp mem s fuel = true

/-- **QF2 (fast prepass): the frozen prepass accepts with the same cuts and node count.** -/
def Stmt_fastPrepassQ : Prop :=
  ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (grp : Array Nat)
    (mem : Array (List Nat)) (keys : Array Nat) (r fuel : Nat) (st : St1),
    E.WF →
    ExecQF.prepass1q (TwoLevel.ExecF.mkPre (ofCols E)) (ofCols E) W G list data grp mem keys r fuel = some st →
    ∃ st', prepass1q (ofCols E) W G list data grp mem keys r fuel = some st' ∧ st'.cuts = st.cuts ∧
      st'.nodes = st.nodes

/-- **QF3 (setup checks): the fast copies are the frozen functions.** -/
def Stmt_fastSetupQ : Prop :=
  (∀ (P Q : PB), ExecQF.symBF P Q = symB P Q) ∧
  (∀ (I : Inst) (B : CertB), ExecQF.basisOKF I B = basisOK I B) ∧
  (∀ (I : Inst) (E : Cols), ExecQF.colOKF I E = colOK I E) ∧
  (∀ (I : Inst) (b : Bool) (E : Cols), ExecQF.sideOKF I b E = sideOK I b E)

end Code
end CDCert
