import Code.Reduce
import Code.ExecComposeQ
open CDCert.Code
-- each proof has exactly the frozen statement's type (Code/Spec.lean v1 201940fd; Code/ExecSpec.lean v1 e6eeab0c)
example : Stmt_basisCert := stmt_basisCert
example : Stmt_stabReduction := stmt_stabReduction
example : Stmt_cssReduction := stmt_cssReduction
example : Stmt_witness := stmt_witness
example : Stmt_l1qNodeSound := stmt_l1qNodeSound
example : Stmt_l1qCover := stmt_l1qCover
example : Stmt_codeDist := stmt_codeDist
example : Stmt_basisExec := stmt_basisExec
example : Stmt_colExec := stmt_colExec
example : Stmt_sideExec := stmt_sideExec
example : Stmt_cssExec := stmt_cssExec
example : Stmt_witnessExec := stmt_witnessExec
example : Stmt_l1qNodeExec := stmt_l1qNodeExec
example : Stmt_cutRepQ := stmt_cutRepQ
example : Stmt_groupQExec := stmt_groupQExec
example : Stmt_execCode := stmt_execCode
example : Stmt_execCSS := stmt_execCSS
#print axioms stmt_basisCert
#print axioms stmt_stabReduction
#print axioms stmt_cssReduction
#print axioms stmt_witness
#print axioms stmt_l1qNodeSound
#print axioms stmt_l1qCover
#print axioms stmt_codeDist
#print axioms stmt_basisExec
#print axioms stmt_colExec
#print axioms stmt_sideExec
#print axioms stmt_cssExec
#print axioms stmt_witnessExec
#print axioms stmt_l1qNodeExec
#print axioms stmt_cutRepQ
#print axioms stmt_groupQExec
#print axioms stmt_execCode
#print axioms stmt_execCSS
