import Formal.StateAllocation

namespace HYM072
namespace StackProgram

theorem control_state_allocation [DecidableEq K] (a : StateAllocation A B) {p : Program K A}
    {s t : Memory K A} {n : ℕ} (run : Executes p s n t) :
    Executes (p.allocateState a) (a.mem s) n (a.mem t) := by
  sorry

end StackProgram
end HYM072
