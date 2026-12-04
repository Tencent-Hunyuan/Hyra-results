import Formal.StateAllocation
namespace HYM072
namespace StackProgram

private theorem state_op [DecidableEq K] (a : StateAllocation A B) (x : Op K A) (s : Memory K A) :
    (x.allocateState a).exec (a.mem s)=a.mem (x.exec s) := by
  cases x <;> simp [StateAllocation.mem,Op.allocateState,Op.exec,a.retract _,Function.comp_def]

theorem control_state_allocation [DecidableEq K] (a : StateAllocation A B) {p : Program K A}
    {s t : Memory K A} {n : ℕ} (run : Executes p s n t) :
    Executes (p.allocateState a) (a.mem s) n (a.mem t) := by
  induction run with
  | step x s => rw [← state_op]; exact .step .. 
  | seq _ _ ih jh => exact .seq ih jh
  | yes h _ ih => exact .yes (by simpa [StateAllocation.mem,a.retract _,Function.comp_def] using h) ih
  | no h _ ih => exact .no (by simpa [StateAllocation.mem,a.retract _,Function.comp_def] using h) ih
  | stop h => exact .stop (by simpa [StateAllocation.mem,a.retract _,Function.comp_def] using h)
  | again h _ _ ih jh => exact .again (by simpa [StateAllocation.mem,a.retract _,Function.comp_def] using h) ih jh

end StackProgram
end HYM072
