/- Type checks against the frozen statements (GenFastSpec 64eaec20, GenFastCompSpec b3c1569f) and axioms. . -/
import Group.GenFastComp

open CDCert.Group
example : Stmt_symOKF := stmt_symOKF
example : Stmt_genOKF := stmt_genOKF
example : Stmt_genQOKF := stmt_genQOKF
example : Stmt_execCodeGenF := stmt_execCodeGenF
example : Stmt_execCSSGenF := stmt_execCSSGenF
example : Stmt_execCodeQGenF := stmt_execCodeQGenF
example : Stmt_execCSSQGenF := stmt_execCSSQGenF

#print axioms stmt_symOKF
#print axioms stmt_genOKF
#print axioms stmt_genQOKF
#print axioms stmt_execCodeGenF
#print axioms stmt_execCSSGenF
#print axioms stmt_execCodeQGenF
#print axioms stmt_execCSSQGenF
