/- QF1–QF3: type check against the frozen statements, and their axioms. -/
import Code.FastQMain

example : CDCert.Code.Stmt_fastTaskQ := CDCert.Code.ExecQF.stmt_fastTaskQ
example : CDCert.Code.Stmt_fastPrepassQ := CDCert.Code.ExecQF.stmt_fastPrepassQ
example : CDCert.Code.Stmt_fastSetupQ := CDCert.Code.ExecQF.stmt_fastSetupQ

#print axioms CDCert.Code.ExecQF.stmt_fastTaskQ
#print axioms CDCert.Code.ExecQF.stmt_fastPrepassQ
#print axioms CDCert.Code.ExecQF.stmt_fastSetupQ
