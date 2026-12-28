/- Non-vacuity toy and rejected inputs for the Q leaf (kernel evaluation). .
Code: 2 detectors, 4 columns: c0 = {d0} (selected), c1 = {d0, d1}, c2 = {d1}, c3 = {d1}; avail = {c1, c2, c3};
packing ds = [d0] (free neighbourhood {c1}). At slack 0 the Q leaf is accepted (no completion of size ≤ 1); at
slack 1 it is rejected, correctly: {c1, c2} is a completion of size 2. -/
import TwoLevel.QuotExec

open Matrix

namespace CDCert.TwoLevel
open CDCert Exec Fast

def toyE : Cols := ⟨2, 0, 4, #[[0], [0, 1], [1], [1]], #[[], [], [], []]⟩
def toyAvail : ByteArray := ⟨#[0, 1, 1, 1]⟩
def toySynd : ByteArray := ⟨#[1, 0]⟩
def toySel : Finset (Fin 4) := {0}
def toyAv : Finset (Fin 4) := {1, 2, 3}

theorem toy_wf : toyE.WF := by decide

theorem toy_accept0 : quotX (ofCols toyE) toyAvail toySynd [0] 0 = true := by decide +kernel
/-- Rejected: slack 1 (a completion of size 2 exists, see `toy_completion`). -/
theorem toy_reject1 : quotX (ofCols toyE) toyAvail toySynd [0] 1 = false := by decide +kernel
/-- Rejected: slack 3 is not supported. -/
theorem toy_reject3 : quotX (ofCols toyE) toyAvail toySynd [0] 3 = false := by decide +kernel
/-- Rejected: a key that is not constant on the domain of d1 ({c1, c2, c3}). -/
theorem toy_rejectKey : quotCheck (ofCols toyE) #[1, 0] toyAvail toySynd [[1, 2, 3]] 0 = false := by decide +kernel

theorem toy_hav : ∀ c : Fin toyE.n, toyAvail.get! c.val = if c ∈ toyAv then 1 else 0 := by decide
theorem toy_hsy : ∀ d : Fin toyE.m, toySynd.get! d.val = if (toyE.toMat.H *ᵥ ind toySel) d ≠ 0 then 1 else 0 := by
  decide

/-- The accepted leaf yields the semantic conclusion through X9a and T9. -/
theorem toy_noCompletion : NoCompletion toyE.toMat toySel toyAv 1 := by
  have hq : quotCheck (ofCols toyE) (keyOf (ofCols toyE) (domsOf (ofCols toyE) toyAvail [0]) 0x243f6a8885a308d3)
      toyAvail toySynd (domsOf (ofCols toyE) toyAvail [0]) 0 = true := by decide +kernel
  have hr := stmt_quotCheckExec toyE _ toySel toyAv toyAvail toySynd [0] 0 toy_wf rfl toy_hav rfl toy_hsy hq
  have hdisj : Disjoint toySel toyAv := by
    rw [Finset.disjoint_left]; decide
  have hodd : ∀ d ∈ [0], toyE.toMat.odd toySel d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact ⟨by decide, by decide⟩
  exact stmt_quotSound toyE.toMat 62 _ toySel toyAv [0] 0 hdisj (by decide) hodd (List.pairwise_singleton _ _) hr

/-- The rejection at slack 1 is necessary: {c1, c2} completes sel to zero syndrome. -/
theorem toy_completion : toyE.toMat.H *ᵥ ind (toySel ∪ ({1, 2} : Finset (Fin 4))) = 0 := by decide

end CDCert.TwoLevel
