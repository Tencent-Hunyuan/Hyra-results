import Formal.ParserDecision
import Formal.PromiseKarp

namespace HYM072
namespace StackProgram
open Turing Polynomial

theorem polynomial_extension_on_encodings [DecidableEq K] [Fintype K] [Fintype V] (p : Program K V)
    (input output : K) (v : V) (D : Polynomial ℕ) (encode answer : A → Bits)
    (exec : ∀ a,∃ z j,j≤D.eval (encode a).length ∧ Executes p ⟨v,Function.update (fun _ => []) input (encode a)⟩ j z ∧
      z.tapes output=answer a) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ a,g (encode a)=answer a := by
  sorry

end StackProgram
end HYM072
