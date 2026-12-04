import Formal.SequenceMaps

namespace HYM072.PolynomialMaps
open FramedMachine (frame)
open BitStreams (transduce)
open Polynomial

theorem pack_append (A : Format) (xs ys : List A.Val) :
    packList A (xs++ys)=packList A xs++packList A ys := by
  sorry


theorem item_count_bound (A : Format) (xs : List A.Val) : xs.length≤(packList A xs).length := by
  sorry


theorem list_cons (A : Format) : Maps (A.pair (sequence A)) (sequence A) (fun p => p.1::p.2) := by
  sorry


theorem list_append (A : Format) : Maps ((sequence A).pair (sequence A)) (sequence A) (fun p => p.1++p.2) := by
  sorry


theorem list_length (A : Format) : Maps (sequence A) natural List.length := by
  sorry


theorem list_tail (A : Format) : Maps (sequence A) (sequence A) List.tail := by
  sorry


theorem list_head (A : Format) (fallback : A.Val) :
    Maps (sequence A) A (fun xs => xs.headD fallback) := by
  sorry

end HYM072.PolynomialMaps
