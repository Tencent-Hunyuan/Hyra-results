import TwoLevel.Toy
import TwoLevel.S0
import TwoLevel.Proj
import TwoLevel.StrongMin
import TwoLevel.L1Sound
import TwoLevel.L1Cover
import TwoLevel.L2Sound
import TwoLevel.Compose
import TwoLevel.ExecL1
import TwoLevel.ExecL2
import TwoLevel.ExecPlan
import TwoLevel.ExecCompose
import TwoLevel.ExecToy
open CDCert.TwoLevel
-- each proof has exactly the frozen statement's type (TwoLevelSpec v3 32fa81f3; ExecSpec v2 41997a71)
example : Stmt_s0Sound := stmt_s0Sound
example : Stmt_projection := stmt_projection
example : Stmt_strongMinExists := stmt_strongMinExists
example : Stmt_l1NodeSound := stmt_l1NodeSound
example : Stmt_l1Cover := stmt_l1Cover
example : Stmt_l2NodeSound := stmt_l2NodeSound
example : Stmt_l2Root := stmt_l2Root
example : Stmt_twoLevel := stmt_twoLevel
example : Stmt_twoLevelSym := stmt_twoLevelSym
example : Stmt_l1NodeExec := stmt_l1NodeExec
example : Stmt_cutRep := stmt_cutRep
example : Stmt_l2Exec := stmt_l2Exec
example : Stmt_projExec := stmt_projExec
example : Stmt_groupExec := stmt_groupExec
example : Stmt_execTwoLevel := stmt_execTwoLevel
example : Stmt_execTwoLevelFull := stmt_execTwoLevelFull
example : Stmt_execTwoLevelSym := stmt_execTwoLevelSym
#print axioms stmt_s0Sound
#print axioms stmt_projection
#print axioms stmt_strongMinExists
#print axioms stmt_l1NodeSound
#print axioms stmt_l1Cover
#print axioms stmt_l2NodeSound
#print axioms stmt_l2Root
#print axioms stmt_twoLevel
#print axioms stmt_twoLevelSym
#print axioms stmt_l1NodeExec
#print axioms stmt_cutRep
#print axioms stmt_l2Exec
#print axioms stmt_projExec
#print axioms stmt_groupExec
#print axioms stmt_execTwoLevel
#print axioms stmt_execTwoLevelFull
#print axioms stmt_execTwoLevelSym
#print axioms CDCert.TwoLevel.Toy.t3_conclusion
#print axioms CDCert.TwoLevel.Toy.t3_malformed
#print axioms CDCert.TwoLevel.Toy.t1_conclusion
#print axioms CDCert.TwoLevel.Toy.t2_conclusion
#print axioms CDCert.TwoLevel.ExecToy.toy_x6
#print axioms CDCert.TwoLevel.ExecToy.toy_x7
#print axioms CDCert.TwoLevel.ExecToy.toy_x8
#print axioms CDCert.TwoLevel.ExecToy.toy_x3
#print axioms CDCert.TwoLevel.ExecToy.toy_reject_budget
#print axioms CDCert.TwoLevel.ExecToy.toy_reject_emit
#print axioms CDCert.TwoLevel.ExecToy.toy_reject_closed
#print axioms CDCert.TwoLevel.ExecToy.toy_reject_group
#print axioms CDCert.TwoLevel.ExecToy.toy_reject_transfer
