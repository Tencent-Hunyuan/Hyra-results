import Formal.FoldStack

namespace HYM072
namespace StackProgram

theorem fold_stack_execution [DecidableEq K] (k : K) (pack : Option Bool → V) (guard : V → Bool)
    (flag : ∀ x, guard (pack x)=x.isSome) (p : Program K V) (x : List Bool)
    (data : List Bool → K → List Bool) (cost : ℕ) (v : V)
    (body : ∀ u b t, u++(b::t)=x → ∃ w, Within p ⟨pack (some b),Function.update (data u) k t⟩ cost
      ⟨w,Function.update (data (u++[b])) k t⟩) :
    Within (foldStack k pack guard p) ⟨v,Function.update (data []) k x⟩ (x.length*(cost+2)+2)
      ⟨pack none,Function.update (data x) k []⟩ := by
  sorry

end StackProgram
end HYM072
