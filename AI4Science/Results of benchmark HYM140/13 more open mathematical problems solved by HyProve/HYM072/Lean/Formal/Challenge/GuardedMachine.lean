import Formal.GuardedMachine

namespace HYM072
namespace GuardedMachine
open Turing Polynomial

theorem guarded_bit_machine (f : Bits → Bits) (M : TM2ComputableInPolyTime id id f) (fall : Bits) :
    Nonempty (TM2ComputableInPolyTime id id (choose f fall)) := by
  sorry

end GuardedMachine
end HYM072
