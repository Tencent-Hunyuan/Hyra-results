/-
Code/QS1Axioms.lean — the streaming checker's final statement QS1, closed .
QS1 (`Stmt_streamTaskQ`, Code/ExecQSSpec.lean 81318188) from QS0a–c and the refinement proof
. Type check of the frozen statement text and the axioms used.
-/
import Code.ExecQSProof
import Code.ExecQS0

namespace CDCert
namespace Code
namespace Exec

theorem stmt_streamTaskQ : Stmt_streamTaskQ := streamTask_of_qs0 rdv_local rdList_local rdPairs_local

example : Stmt_streamTaskQ := stmt_streamTaskQ
example : Stmt_rdvLocal := rdv_local
example : Stmt_rdListLocal := rdList_local
example : Stmt_rdPairsLocal := rdPairs_local

end Exec
end Code
end CDCert

#print axioms CDCert.Code.Exec.stmt_streamTaskQ
#print axioms CDCert.Code.Exec.rdv_local
#print axioms CDCert.Code.Exec.rdList_local
#print axioms CDCert.Code.Exec.rdPairs_local
