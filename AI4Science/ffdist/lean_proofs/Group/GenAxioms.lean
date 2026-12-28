/- Type checks against the frozen statements (Group/GenSpec.lean 92ff54fe) and axioms. . -/
import Group.GenCompose

open CDCert.Group
example : Stmt_symCompose := stmt_symCompose
example : Stmt_l1CoverGen := stmt_l1CoverGen
example : Stmt_l1qCoverGen := stmt_l1qCoverGen
example : Stmt_l1QCoverGen := stmt_l1QCoverGen
example : Stmt_genExec := stmt_genExec
example : Stmt_genQExec := stmt_genQExec
example : Stmt_execCodeGen := stmt_execCodeGen
example : Stmt_execCSSGen := stmt_execCSSGen
example : Stmt_execCodeQGen := stmt_execCodeQGen
example : Stmt_execCSSQGen := stmt_execCSSQGen

#print axioms stmt_symCompose
#print axioms stmt_l1CoverGen
#print axioms stmt_l1qCoverGen
#print axioms stmt_l1QCoverGen
#print axioms stmt_genExec
#print axioms stmt_genQExec
#print axioms stmt_execCodeGen
#print axioms stmt_execCSSGen
#print axioms stmt_execCodeQGen
#print axioms stmt_execCSSQGen
