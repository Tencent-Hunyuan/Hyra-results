/- Type and axiom check of the Q-leaf theorems against the statements of TwoLevel/QuotSpec.lean. . -/
import TwoLevel.QuotToy
import TwoLevel.QuotExecF

open CDCert.TwoLevel

example : Stmt_quotSound := stmt_quotSound
example : Stmt_quotLeaf := stmt_quotLeaf
example : Stmt_quotCheckExec := stmt_quotCheckExec
example : Stmt_quotExec := stmt_quotExec
example : Stmt_quotCheckFExec := stmt_quotCheckFExec

#print axioms stmt_quotSound
#print axioms stmt_quotLeaf
#print axioms stmt_quotCheckExec
#print axioms stmt_quotExec
#print axioms stmt_quotCheckFExec
#print axioms toy_noCompletion
#print axioms toy_accept0
#print axioms toy_reject1
#print axioms toy_reject3
#print axioms toy_rejectKey
#print axioms toy_completion
