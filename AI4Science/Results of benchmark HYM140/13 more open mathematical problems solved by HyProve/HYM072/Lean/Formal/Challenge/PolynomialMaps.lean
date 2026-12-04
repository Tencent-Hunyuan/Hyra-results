import Formal.PolynomialMaps

namespace HYM072.PolynomialMaps
open Turing
open FramedMachine (frame)
open BitStreams (transduce result)

theorem split_action (l r : Bool→BitStreams.Emit×BitStreams.Emit) (p x : Bits) :
    transduce (splitRule l r) .tag (frame p x)=
      (mapChunks (fun b => (l b).1) p++mapChunks (fun b => (r b).1) x,
       mapChunks (fun b => (l b).2) p++mapChunks (fun b => (r b).2) x) := by
  sorry


theorem map_zero (w : Bits) : mapChunks (fun _ => noneOut) w=[] := by
  sorry


theorem map_one (w : Bits) : mapChunks oneOut w=w := by
  sorry


theorem from_machine (A B : Format) (f : A.Val→B.Val) (g : Bits→Bits)
    (G : Nonempty (TM2ComputableInPolyTime id id g)) (eq : ∀ x,g (A.bits x)=B.bits (f x)) : Maps A B f := by
  sorry


theorem compose {A B C : Format} {f : A.Val→B.Val} {g : B.Val→C.Val} (F : Maps A B f) (G : Maps B C g) :
    Maps A C (g ∘ f) := by
  sorry


theorem duplicate (A : Format) : Maps A (A.pair A) (fun x => (x,x)) := by
  sorry


theorem first (A B : Format) : Maps (A.pair B) A Prod.fst := by
  sorry


theorem second (A B : Format) : Maps (A.pair B) B Prod.snd := by
  sorry


theorem swap (A B : Format) : Maps (A.pair B) (B.pair A) Prod.swap := by
  sorry


theorem append : Maps (raw.pair raw) raw (fun z => z.1++z.2) := by
  sorry


theorem on_second (A : Format) {B C : Format} {f : B.Val→C.Val} (F : Maps B C f) :
    Maps (A.pair B) (A.pair C) (fun z => (z.1,f z.2)) := by
  sorry


theorem pair {A B C : Format} {f : A.Val→B.Val} {g : A.Val→C.Val} (F : Maps A B f) (G : Maps A C g) :
    Maps A (B.pair C) (fun x => (f x,g x)) := by
  sorry


theorem constant (A B : Format) (v : B.Val) : Maps A B (fun _ => v) := by
  sorry


theorem identity (A : Format) : Maps A A id := by
  sorry

end HYM072.PolynomialMaps
