import Formal.ExpansionSections
import Formal.Proof.ExpansionSections
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

private theorem next_section (z : WeightedWire) (rb : ℚ) :
    straightEval shiftLists (clean (endLeft z rb) (rightSection z) [])=some (clean (startRight z rb) (rightSection z) []) := by
  simp only [straightEval,shiftLists,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | (rename_i k; cases k <;> rfl)

theorem both_expansion_lists (RB RG : Polynomial ℚ) (bc : nonnegativeCoeffs RB) :
    ∃ a : Action R, ∃ P : Polynomial ℕ,∀ z : WeightedWire,
    let N := inputSize z
    let rb := RB.eval (N:ℚ)
    admissibleWeights z N rb (RG.eval (N:ℚ))=true →
    Runs a (Function.update (fun _ => []) (.text : R) (weightedField.write z))
      (clean (endRight z rb) (thresholds z) []) (P.eval N) := by
  obtain ⟨scan,A,read⟩ := weighted_summary_program RB bc
  obtain ⟨prep,F,setup⟩ := straight_program expansionSetup
  obtain ⟨one,H,left⟩ := counted_expansion_section false
  obtain ⟨shift,G,move⟩ := straight_program shiftLists
  obtain ⟨two,J,right⟩ := counted_expansion_section true
  let U := Polynomial.X+A
  let V := U+F.comp U+repeatCap RB RG
  let W := V+H.comp V
  let Z := W+G.comp W
  refine ⟨(((scan.seq prep).seq one).seq shift).seq two,A+F.comp U+H.comp V+G.comp W+J.comp Z,?_⟩
  intro z; dsimp only; intro pass
  let N := inputSize z
  let rb := RB.eval (N:ℚ)
  let s := outputScale z
  let xs := liftedSingles z.2.1
  let ys := z.2.2.1
  have init (i : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) i).length≤N := by cases i <;> simp [N,inputSize,Function.update]
  have ⟨pos,weight⟩ := accepted_repeat_bounds RB RG z pass
  have a := read z
  have wa (i : R) : (summaryStore z rb i).length≤U.eval N := by simpa only [U,eval_add,eval_X] using stack_width_after a init i
  have b := setup _ _ _ wa (expansion_setup_eval z rb pos)
  have wb (i : R) : (clean (startLeft z rb) (sectionBytes z) [] i).length≤V.eval N := by
    have bound := stack_width_after b wa i
    exact bound.trans (by simp [V,eval_add,eval_comp])
  obtain ⟨_,terms⟩ := weighted_raw_counts (weightedField.write z) z (decode_written weighted_codec z)
  change z.2.1.length+ys.length≤N at terms
  have nl : xs.length=z.2.1.length := by simp [xs,liftedSingles]
  have size : N≤V.eval N := by simp [V,U,eval_add]; omega
  have reps : (repeatCap RB RG).eval N≤V.eval N := by simp [V,eval_add]
  have front : sectionBytes z=uint xs.length++(xs.flatMap (code false)++rightSection z) := by
    rw [nl,show xs.flatMap (code false)=_ from single_record_bytes z.2.1]; simp [sectionBytes,Encoding.Field.list,List.append_assoc]
  have sc : value (startLeft z rb .scale)=s := expansion_scale_value z rb pos
  have c := left xs (startLeft z rb) (rightSection z) s (V.eval N) rfl rfl sc rfl rfl rfl (by omega)
    (fun e h => let h' := weight e (List.mem_append_left _ h); ⟨h'.1,h'.2.trans reps⟩) (front ▸ wb)
  rw [←front] at c
  have wc (i : R) : (clean (endLeft z rb) (rightSection z) [] i).length≤W.eval N := by
    simpa only [W,eval_add,eval_comp,endLeft,xs,s] using stack_width_after c wb i
  have d := move _ _ _ wc (next_section z rb)
  have wd (i : R) : (clean (startRight z rb) (rightSection z) [] i).length≤Z.eval N := by
    simpa only [Z,eval_add,eval_comp] using stack_width_after d wc i
  have more : V.eval N≤Z.eval N := by simp [Z,W,eval_add]; omega
  have back : rightSection z=uint ys.length++(ys.flatMap (code true)++thresholds z) := by
    simp [ys,rightSection,Encoding.Field.list,pair_record_bytes,List.append_assoc]
  have e := right ys (startRight z rb) (thresholds z) s (Z.eval N) rfl rfl sc rfl rfl rfl (by omega)
    (fun e h => let h' := weight e (List.mem_append_right _ h); ⟨h'.1,h'.2.trans (reps.trans more)⟩) (back ▸ wd)
  rw [←back] at e
  simpa only [eval_add,eval_comp,rb,N,s,ys,xs,endRight,endLeft,startLeft] using
    run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _
      (run_sequence _ _ _ _ _ _ _ a b) c) d) e

end HYM072.WeightSummary
