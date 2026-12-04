import Formal.BitStreams

namespace HYM072.BitStreams
open Turing Polynomial
open MachineCleanup (Run)
variable [Fintype S] (F : Trans S) (init : S) (sep suffix : Bits)

theorem output_stream_lengths (F : Trans S) (s : S) (w : Bits) :
    (transduce F s w).1.length≤2*w.length ∧ (transduce F s w).2.length≤2*w.length := by
  sorry


theorem stream_machine : Nonempty (TM2ComputableInPolyTime id id (result F init sep suffix)) := by
  sorry

end HYM072.BitStreams
