/- Proof of K7Q (Stmt_codeDistQ): v1's stmt_codeDist (Reduce.lean, ) verbatim, using K6Q. . -/
import Code.Reduce
import Code.L1QCoverQ

open Matrix BigOperators

namespace CDCert.Code
open CDCert CDCert.TwoLevel

theorem stmt_codeDistQ : Stmt_codeDistQ := by
  intro C W G key roots ts hcomp hG hkey hcov hlen hroots
  have hnone : ∀ y : Finset (Fin (3 * C.n)), StronglyMinimal C.colMat y → QSimple grp3 y → y.card ≤ W → False := by
    intro y hy hq hc
    obtain ⟨g, _, hm⟩ := stmt_l1QCover C.colMat grp3 W G ∅ key roots ts hG hkey hcov hlen hroots y hy hq hc
    exact Finset.notMem_empty _ hm
  apply stmt_stabReduction C W hcomp
  intro y hq hlog
  by_contra hle; push Not at hle
  obtain ⟨y', hy', hsm⟩ := stmt_strongMinExists C.colMat y hlog
  exact hnone y' hsm (fun a ha b hb h => hq a (hy' ha) b (hy' hb) h) ((Finset.card_le_card hy').trans hle)

end CDCert.Code
