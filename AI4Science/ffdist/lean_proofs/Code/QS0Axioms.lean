/- QS0a–c against the frozen statement text (Code/ExecQSSpec.lean 81318188), and their axioms. . -/
import Code.ExecQS0
open CDCert.Code.Exec

example : Stmt_rdvLocal := rdv_local
example : Stmt_rdListLocal := rdList_local
example : Stmt_rdPairsLocal := rdPairs_local

#print axioms rdv_local
#print axioms rdList_local
#print axioms rdPairs_local
