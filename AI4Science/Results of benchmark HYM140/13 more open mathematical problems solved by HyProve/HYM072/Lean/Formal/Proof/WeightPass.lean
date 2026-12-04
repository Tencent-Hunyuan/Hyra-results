import Formal.WeightPass
import Formal.Proof.WeightSummary
import Formal.Proof.WeightedSyntaxSpec
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open WeightedRecords RegisterAction Encoding BitArithmetic Polynomial

private theorem init_eval (z : WeightedWire) :
    straightEval prepare (Function.update (fun _ => []) (.text : R) (weightedField.write z))=
      some (clean (startBase z) (sectionBytes z) []) := by
  have wire : weightedField.write z=unarySize z.1++sectionBytes z := by
    simp [weightedField,instanceField,Encoding.Field.pair,unaryField,fracField,sectionBytes,rightSection,thresholds,WeightReader.singles,WeightReader.pairs,List.append_assoc]
  simp only [straightEval,prepare,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,WordExpr.digits,
    Function.update_self,Function.update_of_ne (by decide : (Reg.text:R)≠.aux .size),
    Function.update_of_ne (by decide : (Reg.text:R)≠.aux .tmp),read_unary_code,wire,Option.map_some,bind,pure,Option.bind_some]
  congr 1; funext i; cases i <;> first | rfl | (rename_i k; cases k <;> first | rfl | simp [clean,startBase,inputSize,wire,Function.update])

private theorem section_program (p : Bool) (dest : Aux) (d : dest≠.valid) (sz : dest≠.size) (rb : ℕ → ℚ)
    (limit : RatioExpr R) (val : ∀ x,limit.eval x=rb (x (.aux .size))) (den : ∀ x,0<limit.den.eval x) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (first : Bool) (xs : List Entry) (rest : Bits) (B : ℕ),
      b .valid=[first] → xs.length≤B → (∀ i,(clean b (uint xs.length++(xs.flatMap (code p)++rest)) [] i).length≤B) →
      Runs a (clean b (uint xs.length++(xs.flatMap (code p)++rest)) [])
        (clean (afterSection b dest xs (rb (value (b .size))) first) rest []) (P.eval B) := by
  obtain ⟨head,H,read⟩ := count_field_program dest
  obtain ⟨loop,F,fold⟩ := weight_flag_fold p limit rb val den
  let U := Polynomial.X+H+1
  refine ⟨head.seq loop,H+F.comp U,?_⟩
  intro b f xs t B flag nB width
  let b' := withCount b dest xs.length
  let raw := xs.flatMap (code p)++t
  have start := read b xs.length raw B width
  have widths (i : R) : (clean b' raw (payload xs.length).reverse i).length≤U.eval B := by
    have v := stack_width_after start width i
    exact v.trans (by simp [U,eval_add])
  have trueBit : b' .valid=[f] := by simpa [b',withCount,Function.update,d.symm] using flag
  have eq : value (payload xs.length).reverse=xs.length := by simp [word_value_unpack,unpack_payload]
  have sizeEq : b' .size=b .size := Function.update_of_ne sz.symm .. 
  have next := fold b' f xs t (payload xs.length).reverse (U.eval B) trueBit (by simp [U,eval_add])
    (fun i => widths (.aux i)) (widths .text) eq (widths .count) (by simp [U,eval_add]; omega)
  rw [sizeEq] at next
  simpa only [eval_add,eval_comp,afterSection,b',raw] using run_sequence _ _ _ _ _ _ _ start next

theorem weighted_scan_program (RB : Polynomial ℚ) (hc : nonnegativeCoeffs RB) :
    ∃ scan : Action R,∃ P : Polynomial ℕ,∀ z : WeightedWire,
      Runs scan (Function.update (fun _ => []) (.text : R) (weightedField.write z))
        (clean (finalBase z (RB.eval (inputSize z:ℚ))) (thresholds z) []) (P.eval (inputSize z)) := by
  obtain ⟨n,d,dp,eval⟩ := rational_polynomial_words RB hc (Reg.aux (X:=Aux) .size)
  let limit := rationalExpr n d
  let rb := fun N : ℕ => RB.eval (N:ℚ)
  have den (x : R → ℕ) : 0<limit.den.eval x := by simpa [limit,rationalExpr,numeral_eval] using dp
  obtain ⟨start,A,prep⟩ := straight_program prepare
  obtain ⟨one,B,line⟩ := section_program false .singles (by decide) (by decide) rb limit eval den
  obtain ⟨two,C,pair⟩ := section_program true .pairs (by decide) (by decide) rb limit eval den
  let L := Polynomial.X+A
  let M := L+B.comp L
  refine ⟨(start.seq one).seq two,A+B.comp L+C.comp M,?_⟩; intro z
  let N := inputSize z
  let init := Function.update (fun _ => []) (.text : R) (weightedField.write z)
  have budget (i : R) : (init i).length≤N := by cases i <;> simp [init,Function.update,N,inputSize]
  have a := prep _ _ N budget (init_eval z)
  have wa (i : R) : (clean (startBase z) (sectionBytes z) [] i).length≤L.eval N := by
    simpa only [L,eval_add,eval_X] using stack_width_after a budget i
  obtain ⟨_,num⟩ := weighted_raw_counts (weightedField.write z) z (decode_written weighted_codec z)
  change z.2.1.length+z.2.2.1.length≤N at num
  let xs := liftedSingles z.2.1
  have nxs : xs.length=z.2.1.length := by simp [xs,liftedSingles]
  have bytes : sectionBytes z=uint xs.length++(xs.flatMap (code false)++rightSection z) := by
    rw [nxs,show xs.flatMap (code false)=_ from single_record_bytes z.2.1]; simp [sectionBytes,Encoding.Field.list,List.append_assoc]
  have more : N≤L.eval N := by simp [L,eval_add]
  have b := line (startBase z) true xs (rightSection z) (L.eval N) rfl (by omega) (bytes ▸ wa)
  rw [←bytes,show value (startBase z .size)=N from HeaderStage.value_of_binary_size N] at b
  have wa' (i : R) : (clean (middleBase z (rb N)) (rightSection z) [] i).length≤M.eval N := by
    simpa only [M,eval_add,eval_comp,middleBase,xs] using stack_width_after b wa i
  have pe : rightSection z=uint z.2.2.1.length++(z.2.2.1.flatMap (code true)++thresholds z) := by
    simp [rightSection,Encoding.Field.list,pair_record_bytes,List.append_assoc]
  have c := pair (middleBase z (rb N)) (firstOK z (rb N)) z.2.2.1 (thresholds z) (M.eval N)
    (by simp [middleBase,afterSection,firstOK,flags]) (by simp [M,eval_add]; omega) (pe ▸ wa')
  have se : value (middleBase z (rb N) .size)=N := HeaderStage.value_of_binary_size N
  rw [←pe,se] at c
  simpa only [eval_add,eval_comp,N,rb,finalBase,xs,init] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ a b) c

end HYM072.WeightSummary
