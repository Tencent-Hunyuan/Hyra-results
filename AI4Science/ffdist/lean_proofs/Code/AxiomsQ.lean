/- Type and axiom check of the v2 (Q-leaf) code theorems against Code/SpecQ.lean and Code/ExecSpecQ.lean, and a
semantic non-vacuity toy for the new `quot` case of node1QOK. . -/
import Code.ExecComposeQQ
import TwoLevel.QuotToy

open Matrix
open CDCert CDCert.Code CDCert.TwoLevel CDCert.TwoLevel.Exec

example : Stmt_l1QNodeSound := stmt_l1QNodeSound
example : Stmt_l1QCover := stmt_l1QCover
example : Stmt_codeDistQ := stmt_codeDistQ
example : Stmt_l1qqNodeExec := stmt_l1qqNodeExec
example : Stmt_cutRepQQ := stmt_cutRepQQ
example : Stmt_execCodeQ := stmt_execCodeQ
example : Stmt_execCSSQ := stmt_execCSSQ

/-- Toy (TwoLevel/QuotToy): at W = 2 the root {c0} with the single record `quot [d0]` (slack 0) is an accepted L1q
node, so K5Q gives the node invariant. -/
theorem toyQ_good : Good1q toyE.toMat (fun c => c.val) 2 [1] ∅ toySel toyAv := by
  have hq : quotCheck (Fast.ofCols toyE) (keyOf (Fast.ofCols toyE) (domsOf (Fast.ofCols toyE) toyAvail [0]) 0x243f6a8885a308d3)
      toyAvail toySynd (domsOf (Fast.ofCols toyE) toyAvail [0]) 0 = true := by decide +kernel
  have hr := stmt_quotCheckExec toyE _ toySel toyAv toyAvail toySynd [0] 0 toy_wf rfl toy_hav rfl toy_hsy hq
  have hodd : ∀ d ∈ [0], toyE.toMat.odd toySel d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact ⟨by decide, by decide⟩
  have hnode : node1QOK toyE.toMat (fun c => c.val) 2 [1] ∅ toySel toyAv (.quot [0]) :=
    ⟨by decide, by decide, hodd, List.pairwise_singleton _ _, 62, _, hr⟩
  have hdisj : Disjoint (toySel : Finset (Fin 4)) toyAv := by rw [Finset.disjoint_left]; decide
  exact stmt_l1QNodeSound _ _ _ _ _ _ _ _ hdisj (by decide) hnode

#print axioms stmt_l1QNodeSound
#print axioms stmt_l1QCover
#print axioms stmt_codeDistQ
#print axioms stmt_l1qqNodeExec
#print axioms stmt_cutRepQQ
#print axioms stmt_execCodeQ
#print axioms stmt_execCSSQ
#print axioms toyQ_good
