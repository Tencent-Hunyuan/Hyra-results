import Formal.ActionRead

namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic LabelReader Encoding Polynomial
variable {R : Type} [DecidableEq R]

theorem read_integer_register (text dst : R) (ne : text≠dst) (s : Store R) (n : ℕ) (tail : Bits)
    (eq : s text=uint n++tail) (empty : s dst=[]) :
    Runs (Action.uint text dst ne) s (Function.update (Function.update s text tail) dst (payload n).reverse)
      (8*(s text).length+8) := by
  sorry


theorem destructive_length_register (text dst : R) (ne : text≠dst) (s : Store R) (empty : s dst=[]) :
    Runs (Action.length text dst ne) s (Function.update (Function.update s text []) dst (s text).length.bits)
      ((s text).length*(6*(s text).length+7)+2) := by
  sorry


theorem skip_unary_register (text : R) (s : Store R) (n : ℕ) (tail : Bits) (eq : s text=unarySize n++tail) :
    Runs (Action.skipUnary text) s (Function.update s text tail) (2*n+3) := by
  sorry


theorem read_sign_register (text dst : R) (ne : text≠dst) (s : Store R) (b : Bool) (tail : Bits) (eq : s text=b::tail)
    (empty : s dst=[]) :
    Runs (Action.sign text dst) s (Function.update (Function.update s text tail) dst [b]) 3 := by
  sorry

end RegisterAction
end HYM072
