/- Proofs of Q9gF / Q10gF / Q9QgF / Q10QgF (Group/GenFastCompSpec, W1): SF3 + the proved Q*g. . -/
import Group.GenFastCompSpec
import Group.GenFast
import Group.GenCompose

namespace CDCert.Group
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.Code CDCert.Code.Exec

theorem stmt_execCodeGenF : Stmt_execCodeGenF := by
  intro I B E W keys roots gens words pre fuel hb hc hg hpre
  exact stmt_execCodeGen I B E W keys roots gens words pre fuel hb hc
    (stmt_genQOKF E keys roots gens words _ _ (matOK_parts hc).2.1 hg) hpre

theorem stmt_execCSSGenF : Stmt_execCSSGenF := by
  intro I B EX EZ W kX rX kZ rZ gX gZ wX wZ preX preZ fuel hb hcss hsx hsz hgx hgz hpx hpz
  exact stmt_execCSSGen I B EX EZ W kX rX kZ rZ gX gZ wX wZ preX preZ fuel hb hcss hsx hsz
    (stmt_genQOKF EX kX rX gX wX _ _ (matOK_parts hsx).2.1 hgx) (stmt_genQOKF EZ kZ rZ gZ wZ _ _ (matOK_parts hsz).2.1 hgz)
    hpx hpz

theorem stmt_execCodeQGenF : Stmt_execCodeQGenF := by
  intro I B E W keys roots gens words pre fuel hb hc hg hpre
  exact stmt_execCodeQGen I B E W keys roots gens words pre fuel hb hc
    (stmt_genQOKF E keys roots gens words _ _ (matOK_parts hc).2.1 hg) hpre

theorem stmt_execCSSQGenF : Stmt_execCSSQGenF := by
  intro I B EX EZ W kX rX kZ rZ gX gZ wX wZ preX preZ fuel hb hcss hsx hsz hgx hgz hpx hpz
  exact stmt_execCSSQGen I B EX EZ W kX rX kZ rZ gX gZ wX wZ preX preZ fuel hb hcss hsx hsz
    (stmt_genQOKF EX kX rX gX wX _ _ (matOK_parts hsx).2.1 hgx) (stmt_genQOKF EZ kZ rZ gZ wZ _ _ (matOK_parts hsz).2.1 hgz)
    hpx hpz

end CDCert.Group
