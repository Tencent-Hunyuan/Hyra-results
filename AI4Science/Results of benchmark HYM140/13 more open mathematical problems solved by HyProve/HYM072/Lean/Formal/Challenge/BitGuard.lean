import Formal.BitGuard

namespace HYM072
namespace BitGuard
open BitArithmetic StackProgram Turing Polynomial

theorem tag_computed_bit (p : Bits → Bool) (M : TM2ComputableInPolyTime id id (fun w => [p w])) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => p w::w)) := by
  sorry


theorem conditional_function (p : Bits → Bool) (f : Bits → Bits) (fallback : Bits)
    (P : TM2ComputableInPolyTime id id (fun w => [p w])) (F : TM2ComputableInPolyTime id id f) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => if p w then f w else fallback)) := by
  sorry

end BitGuard
end HYM072
