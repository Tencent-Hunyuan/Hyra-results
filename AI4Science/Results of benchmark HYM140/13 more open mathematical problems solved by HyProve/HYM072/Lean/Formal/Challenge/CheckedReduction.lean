import Formal.CheckedReduction

namespace HYM072
namespace PromiseKarp
open Encoding Polynomial Turing ParserStage

theorem guarded_stage_reduction (F : Cursor → Option Cursor) (a : Stage F) (f : Bits → Bits)
    (fallback : Bits) (time : Bits → ℕ) (bound : Polynomial ℕ)
    (sim : Simulator (fun w => (F (initial w)).isSome=true) f time)
    (promised : ∀ w,(F (initial w)).isSome=true → time w≤bound.eval w.length) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => if (F (initial w)).isSome then f w else fallback)) := by
  sorry


theorem occurrence_guard_polynomial (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q)
    (simulate : OccWire → GraphWire) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (sourceData Q w).isSome=true)
      (guardOccurrenceReduction (fun n => Q.eval (n:ℚ)) simulate)
      (fun w => D.eval (w.length+⌈1/simulatedGap Q w⌉₊))) :
    Nonempty (TM2ComputableInPolyTime id id (guardOccurrenceReduction (fun n => Q.eval (n:ℚ)) simulate)) := by
  sorry

end PromiseKarp
end HYM072
