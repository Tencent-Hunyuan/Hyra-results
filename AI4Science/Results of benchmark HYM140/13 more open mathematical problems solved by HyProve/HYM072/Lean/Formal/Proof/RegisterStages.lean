import Formal.RegisterStages
import Formal.Proof.WeightedRecords
import Mathlib.Tactic
namespace HYM072.RegisterAction
open BitArithmetic Polynomial
theorem stage_then [DecidableEq R] {size : Z→ℕ} {s t u : Z→Store R}
    (p : PolyStage size s t) (q : PolyStage size t u) : PolyStage size s u := by
  obtain ⟨a,F,one⟩ := p; obtain ⟨b,G,two⟩ := q
  refine ⟨a.seq b,F+G.comp (X+F),?_⟩; intro z B len widths
  have r := one z B len widths
  have h := two z (B+F.eval B) (by omega) (WeightedRecords.stack_width_after r widths)
  simpa only [eval_add,eval_comp,eval_X] using run_sequence _ _ _ _ _ _ _ r h

theorem stage_instructions [DecidableEq R] (size : Z→ℕ) (s t : Z→Store R) (code : List (Instruction R))
    (h : ∀ z,straightEval code (s z)=some (t z)) : PolyStage size s t := by
  obtain ⟨a,P,run⟩ := straight_program code
  exact ⟨a,P,fun z B _ w => run _ _ B w (h z)⟩

theorem stage_from_input [DecidableEq R] [Fintype R] (enc ans : Z→Bits) (src dst : R) (endState : Z→Store R)
    (proof : PolyStage (fun z => (enc z).length) (fun z => Function.update (fun _ => []) src (enc z)) endState)
    (result : ∀ z,endState z dst=ans z) :
    ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ z,f (enc z)=ans z := by
  obtain ⟨a,P,run⟩ := proof
  apply compiled_register_action a src dst enc ans P
  intro z; refine ⟨endState z,run z _ le_rfl ?_,result z⟩
  intro i; by_cases h : i=src <;> simp [Function.update,h]
end HYM072.RegisterAction
