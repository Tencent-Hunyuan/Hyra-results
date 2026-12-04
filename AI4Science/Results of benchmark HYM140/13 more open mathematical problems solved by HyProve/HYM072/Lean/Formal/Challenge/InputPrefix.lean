import Formal.InputPrefix

namespace HYM072
namespace InputPrefix
open Turing
open MachineCleanup (Run)

theorem prepend_mapped_input (f : Bits → Bits) (M : TM2ComputableInPolyTime id id f) (mapBit : Bool → Bool) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => w.map mapBit++f w)) := by
  sorry

end InputPrefix
end HYM072
