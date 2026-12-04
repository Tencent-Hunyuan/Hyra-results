import Formal.BooleanMaps

namespace HYM072.PolynomialMaps
open BitStreams

theorem enabled_word (B : Format) : Maps (bit.plain B) raw (fun x => if x.1 then B.bits x.2 else []) := by
  sorry


theorem not_bit : Maps bit bit (!·) := by
  sorry


theorem choose {A B : Format} {b : A.Val→Bool} {yes no : A.Val→B.Val}
    (test : Maps A bit b) (left : Maps A B yes) (right : Maps A B no) :
    Maps A B (fun x => if b x then yes x else no x) := by
  sorry


theorem raw_tail : Maps raw raw List.tail := by
  sorry


theorem first_bit (B : Format) : Maps (bit.plain B) bit Prod.fst := by
  sorry


theorem after_bit (B : Format) : Maps (bit.plain B) B Prod.snd := by
  sorry


theorem less {A : Format} {f g : A.Val→ℕ} (F : Maps A natural f) (G : Maps A natural g) :
    Maps A bit (fun x => decide (f x<g x)) := by
  sorry

end HYM072.PolynomialMaps
