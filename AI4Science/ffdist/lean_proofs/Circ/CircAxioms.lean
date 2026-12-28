/- Circuit Q (single + two level): each proved theorem has exactly its frozen statement's type; axioms report. . -/
import Circ.CircQ1
import Circ.CircQ2
open CDCert.Circ
example : Stmt_execCircuitQ := stmt_execCircuitQ
example : Stmt_execCircuitQFull := stmt_execCircuitQFull
example : Stmt_execCircuitQGen := stmt_execCircuitQGen
example : Stmt_execCircuitQGenFull := stmt_execCircuitQGenFull
example : Stmt_execTwoLevelQ := stmt_execTwoLevelQ
example : Stmt_execTwoLevelQFull := stmt_execTwoLevelQFull
example : Stmt_execTwoLevelQSym := stmt_execTwoLevelQSym
#print axioms stmt_execCircuitQ
#print axioms stmt_execCircuitQFull
#print axioms stmt_execCircuitQGen
#print axioms stmt_execCircuitQGenFull
#print axioms stmt_execTwoLevelQ
#print axioms stmt_execTwoLevelQFull
#print axioms stmt_execTwoLevelQSym
