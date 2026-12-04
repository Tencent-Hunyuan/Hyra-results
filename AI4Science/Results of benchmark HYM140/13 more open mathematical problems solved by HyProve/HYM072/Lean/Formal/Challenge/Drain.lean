import Formal.Drain

namespace HYM072
namespace StackProgram

theorem consume_stack_execution [DecidableEq K] (k : K) (p : Program K Flag) (x : List Bool)
    (data : ℕ → K → List Bool) (cost : ℕ) (v : Flag)
    (body : ∀ j, j < x.length → ∀ (b : Bool) (rest : List Bool), ∃ w,
      Within p ⟨some b,Function.update (data j) k rest⟩ cost
        ⟨w,Function.update (data (j+1)) k rest⟩) :
    Within (consume k p) ⟨v,Function.update (data 0) k x⟩ (x.length*(cost+2)+2)
      ⟨none,Function.update (data x.length) k []⟩ := by
  sorry

end StackProgram
end HYM072
