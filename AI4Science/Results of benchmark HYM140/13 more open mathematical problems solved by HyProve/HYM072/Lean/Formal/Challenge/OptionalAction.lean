import Formal.OptionalAction

namespace HYM072.RegisterAction
open BitArithmetic Polynomial

theorem optional_action [DecidableEq I] (a : Action I) (c : I) (s u : Store I) (b : Bool) (P : Polynomial ℕ) (B : ℕ)
    (flag : s c=[b]) (run : Runs a (Function.update s c []) u (P.eval B)) :
    Runs (a.counted c) s (if b then u else Function.update s c []) ((optionalCost P).eval B) := by
  sorry

end HYM072.RegisterAction
