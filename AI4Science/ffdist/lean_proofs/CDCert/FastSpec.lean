/-
CDCert/FastSpec.lean — Pinned formal statements for the fast checker `Fast.chunk` (CDCert/FastCore.lean).
v2: `Disjoint sel avail` added to F2/F3. Definitions and `Stmt_*` propositions only; no proofs. The proofs
must establish these verbatim. The target semantics is the frozen `Mat.nodeOK` / `Mat.chunkOK` of Spec.lean
(sha 9f389449, unchanged), via `Cols.toMat` (Impl.lean, already used by D).
-/
import CDCert.Spec
import CDCert.Impl
import CDCert.FastCore

open Matrix

namespace CDCert
namespace Fast

/-- **Representation invariant** of the in-place state for selected set `sel` and available set `avail`:
byte arrays of the right sizes; `avail` byte = 1 exactly on `avail`; `synd` byte = 1 exactly on the odd detectors
of `sel`; `odd` = number of odd detectors; `logm` = bit mask of the nonzero logical rows of `sel` (no higher bits);
scratch `seen` all zero. -/
def Rep (C : Cols) (sel avail : Finset (Fin C.n)) (st : St) : Prop :=
  st.avail.size = C.n ∧ st.synd.size = C.m ∧ st.seen.size = C.n ∧
  (∀ c : Fin C.n, st.avail.get! c.val = if c ∈ avail then 1 else 0) ∧
  (∀ d : Fin C.m, st.synd.get! d.val = if (C.toMat.H *ᵥ ind sel) d ≠ 0 then 1 else 0) ∧
  st.odd = (Finset.univ.filter (fun d : Fin C.m => (C.toMat.H *ᵥ ind sel) d ≠ 0)).card ∧
  (∀ j : Fin C.k, st.logm.testBit j.val = decide ((C.toMat.L *ᵥ ind sel) j ≠ 0)) ∧ st.logm < 2 ^ C.k ∧
  (∀ c : Fin C.n, st.seen.get! c.val = 0)

/-- **F1 (incidence representation).** The executable's incidence lists equal the definitional ones
(`Cols.touch`, used by D), as natural-number lists in increasing column order. -/
def Stmt_touch : Prop :=
  ∀ (C : Cols), C.WF → ∀ d < C.m,
    (ofCols C).touch.getD d [] = ((List.finRange C.n).filter (fun c => decide (d ∈ C.supp.getD c.val []))).map Fin.val

/-- **F2 (restore).** On success, a node returns the state it was given, except for the read position and the
node counter: availability, syndrome, scratch, odd counter and logical mask are restored. -/
def Stmt_restore : Prop :=
  ∀ (C : Cols) (cl : Bool) (W : ℕ) (data : ByteArray) (fuel w : ℕ) (sel avail : Finset (Fin C.n)) (st st' : St),
    C.WF → Disjoint sel avail → Rep C sel avail st → node (ofCols C) cl W data fuel w st = some st' →
    st'.avail = st.avail ∧ st'.synd = st.synd ∧ st'.seen = st.seen ∧ st'.odd = st.odd ∧ st'.logm = st.logm

/-- **F3 (node soundness).** An accepted node, from a state representing (sel, avail), yields an accepted
proof tree under the frozen semantics at weight `w`. -/
def Stmt_nodeSound : Prop :=
  ∀ (C : Cols) (cl : Bool) (W : ℕ) (data : ByteArray) (fuel w : ℕ) (sel avail : Finset (Fin C.n)) (st st' : St),
    C.WF → Disjoint sel avail → Rep C sel avail st → node (ofCols C) cl W data fuel w st = some st' →
    ∃ t : Trace, C.toMat.nodeOK cl W sel avail w t

/-- **F4 (chunk soundness; the statement the executable `cdfast` relies on).** -/
def Stmt_chunkSound : Prop :=
  ∀ (C : Cols) (cl : Bool) (W : ℕ) (data : ByteArray) (keys : Array ℕ) (r : Fin C.n) (st' : St),
    C.WF → chunk (ofCols C) cl W data keys r.val = some st' →
    ∃ t : Trace, C.toMat.chunkOK cl W (fun c => keys.getD c.val 0) r t

end Fast
end CDCert
