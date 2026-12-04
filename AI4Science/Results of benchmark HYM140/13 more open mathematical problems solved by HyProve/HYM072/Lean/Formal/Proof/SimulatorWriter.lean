import Formal.SimulatorWriter
import Formal.Proof.GraphRowMachine
import Formal.Proof.AssemblyRatios
import Formal.Proof.RepeatWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows PromiseKarp Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

private theorem pack_front_eval (f : FieldLayout R) (b : Bank) :
    ∃ s, straightEval (packFront f) (start b)=some s ∧ s .clock=b (workKey .total) ∧ s .tmp=[] ∧
    s (work .p)=[true] ∧ s (work .q)=(f.write (start b)).reverse ∧
    s (work .result)=false::(uint (value (b (workKey .num)))++(b (workKey .chainBuffer)).reverse++(b (workKey .edgeBuffer)).reverse) := by
  simp only [straightEval,packFront,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,WordExpr.eval,WordExpr.digits,
    Function.update_self,bind,Option.bind_some,pure,Option.some.injEq,exists_eq_left']
  simp [prefixed,Function.update,work,workKey,start,state,List.append_assoc]

theorem simulator_packet_writer (layout : FieldLayout R) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    widths b B → value (b (workKey .total))≤B →
    ∃ s,Runs a (start b) s (P.eval B) ∧ s (work .result)=layout.write (start b)++unarySize (value (b (workKey .total)))++
      uint (value (b (workKey .num)))++(b (workKey .chainBuffer)).reverse++(b (workKey .edgeBuffer)).reverse := by
  obtain ⟨head,F,put⟩ := straight_program (packFront layout)
  obtain ⟨loop,G,pushes⟩ := repeated_word_program (.clock:R) (work .p) .tmp (work .result) (by decide)
  obtain ⟨last,H,done⟩ := straight_program finishPack
  let U := Polynomial.X+F
  let V := U+G.comp U
  refine ⟨(head.seq loop).seq last,F+G.comp U+H.comp V,?_⟩
  intro b B width cap
  obtain ⟨s,eq,count,tmp,label,pre,out⟩ := pack_front_eval layout b
  have f := put _ _ _ width eq
  have wf (i : R) : (s i).length≤U.eval B := by simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after f width i
  have g := pushes s _ wf (by rw [count]; exact cap.trans (by simp [U,eval_add])) tmp
  let t := repeatedStore s .clock (work .p) (work .result) (value (s .clock))
  have wg (i : R) : (t i).length≤V.eval B := by simpa only [V,t,eval_add,eval_comp] using WeightedRecords.stack_width_after g wf i
  let endState := Function.update (prefixed [work .result] (t (work .q)).reverse t) (work .q) []
  have h := done _ endState _ wg rfl
  refine ⟨endState,by simpa only [eval_add,eval_comp] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ f g) h,?_⟩
  have ones (k : ℕ) : copiesOf [true] k=List.replicate k true := by induction k <;> simp_all [copiesOf,List.replicate_succ]
  simp [endState,t,repeatedStore,Function.update,prefixed,label,count,out,pre,ones,unarySize,List.append_assoc,show work .result≠work .q by decide,show work .q≠work .result by decide,show work .q≠(.clock:R) by decide]

end HYM072.AssemblyInput
