import Formal.RegisterStages

namespace HYM072.RegisterAction
open BitArithmetic Polynomial

theorem stage_then [DecidableEq R] {size : Z→ℕ} {s t u : Z→Store R}
    (p : PolyStage size s t) (q : PolyStage size t u) : PolyStage size s u := by
  sorry


theorem stage_instructions [DecidableEq R] (size : Z→ℕ) (s t : Z→Store R) (code : List (Instruction R))
    (h : ∀ z,straightEval code (s z)=some (t z)) : PolyStage size s t := by
  sorry


theorem stage_from_input [DecidableEq R] [Fintype R] (enc ans : Z→Bits) (src dst : R) (endState : Z→Store R)
    (proof : PolyStage (fun z => (enc z).length) (fun z => Function.update (fun _ => []) src (enc z)) endState)
    (result : ∀ z,endState z dst=ans z) :
    ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ z,f (enc z)=ans z := by
  sorry

end HYM072.RegisterAction
