/- Proofs of the single-level circuit Q statements CQ1 / CQ2 / CQ1g / CQ2g (Circ/CircSpecQ.lean, frozen 9432983f):
the frozen Q10Q per-side term (`dist_of_none_id` ∘ `l1qq_none`, Code/ExecComposeQQ) on the circuit matrix itself, the
group-cert `l1qq_noneGen` + SF3 for the generator forms, and cdcert `transferOK_sound` for the Full forms (as X7). -/
import Circ.CircSpecQ
import Group.GenCompose
import Group.GenFast

namespace CDCert
namespace Circ
open CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code CDCert.Code.Exec CDCert.Fast

theorem stmt_execCircuitQ : Stmt_execCircuitQ := by
  intro R W keys roots G pre fuel hwf hg hpre
  exact dist_of_none_id R W (l1qq_none R W keys roots G _ _ pre fuel (of_decide_eq_true hwf) hg hpre)

theorem stmt_execCircuitQFull : Stmt_execCircuitQFull := by
  intro F R kappa P A N W keys roots G pre fuel ht hwf hg hpre
  exact transferOK_sound F R kappa P A N W ht (stmt_execCircuitQ R W keys roots G pre fuel hwf hg hpre)

theorem stmt_execCircuitQGen : Stmt_execCircuitQGen := by
  intro R W keys roots gens words pre fuel hwf hg hpre
  have hE : R.WF := of_decide_eq_true hwf
  exact dist_of_none_id R W (CDCert.Group.l1qq_noneGen R W keys roots gens words _ _ pre fuel hE
    (CDCert.Group.stmt_genQOKF R keys roots gens words _ _ hE hg) hpre)

theorem stmt_execCircuitQGenFull : Stmt_execCircuitQGenFull := by
  intro F R kappa P A N W keys roots gens words pre fuel ht hwf hg hpre
  exact transferOK_sound F R kappa P A N W ht (stmt_execCircuitQGen R W keys roots gens words pre fuel hwf hg hpre)

end Circ
end CDCert
