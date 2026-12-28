/- Stmt_fastP2Task: type check against the top-level statement, and print its axioms. -/
import TwoLevel.FastP2Main

example : CDCert.TwoLevel.Stmt_fastP2Task := CDCert.TwoLevel.ExecP2.stmt_fastP2Task

#print axioms CDCert.TwoLevel.ExecP2.stmt_fastP2Task
#print axioms CDCert.TwoLevel.ExecP2.stmt_fastP2TaskChecked
#print axioms CDCert.TwoLevel.ExecP2.taskP2_ref_execF
