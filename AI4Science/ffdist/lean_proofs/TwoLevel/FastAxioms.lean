/- Stmt_fastTask: type check against the frozen statement, and its axioms. -/
import TwoLevel.FastMainF

example : CDCert.TwoLevel.Stmt_fastTask := CDCert.TwoLevel.ExecF.stmt_fastTask

#print axioms CDCert.TwoLevel.ExecF.stmt_fastTask
#print axioms CDCert.TwoLevel.ExecF.wipeB_sound
#print axioms CDCert.TwoLevel.ExecF.packP_pack1
