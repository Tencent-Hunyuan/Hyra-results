import Formal.BinaryTransfer

namespace HYM072
namespace BitArithmetic
open StackProgram

theorem pour_stack_execution [DecidableEq K] (s : K) (ks : List K) (distinct : ks.Nodup) (diff : s∉ks)
    (ts : K → List Bool) (v : Control Bool) :
    Within (pour s ks) ⟨v,ts⟩ ((ts s).length*(ks.length+3)+2)
      ⟨packBit none,Function.update (prefixed ks (ts s).reverse ts) s []⟩ := by
  sorry

end BitArithmetic
end HYM072
