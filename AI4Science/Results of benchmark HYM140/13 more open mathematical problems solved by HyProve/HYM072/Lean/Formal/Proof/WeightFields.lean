import Formal.WeightFields
import Formal.Proof.WeightPass
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction BitArithmetic WeightedRecords Encoding Polynomial

theorem threshold_program_eval (b : Base) (lo hi : Fraction) :
    straightEval thresholdsProgram (clean b (lo.bits++hi.bits) [])=some (clean (thresholdsIntoBase lo hi b) [] []) := by
  simp only [straightEval,thresholdsProgram,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,
    clean,Fraction.bits,List.cons_append,List.nil_append,List.append_assoc,List.head?_cons,List.tail_cons,
    Function.update_of_ne (by decide : (Reg.text:R)≠.aux .signA),Function.update_of_ne (by decide : (Reg.text:R)≠.aux .signB),
    Function.update_of_ne (by decide : (Reg.text:R)≠.aux .numA),Function.update_of_ne (by decide : (Reg.text:R)≠.aux .denA),
    Function.update_of_ne (by decide : (Reg.text:R)≠.aux .numB),Function.update_self,read_uint_code,Option.map_some,
    show readUInt (uint hi.denominator)=some (hi.denominator,[]) by simpa using read_uint_code hi.denominator [],
    bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> rfl

theorem weighted_summary_program (RB : Polynomial ℚ) (hc : nonnegativeCoeffs RB) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text : R) (weightedField.write z))
      (summaryStore z (RB.eval (inputSize z:ℚ))) (P.eval (inputSize z)) := by
  obtain ⟨scan,F,run⟩ := weighted_scan_program RB hc
  obtain ⟨read,G,compile⟩ := straight_program thresholdsProgram
  refine ⟨scan.seq read,F+G.comp (Polynomial.X+F),?_⟩; intro z
  have bound (i : R) : (Function.update (fun _ => []) (.text : R) (weightedField.write z) i).length≤ inputSize z := by
    cases i <;> simp [inputSize,Function.update]
  have tail := compile _ _ _ (stack_width_after (run z) bound) (threshold_program_eval (finalBase z _) _ _)
  simpa only [eval_add,eval_comp,eval_X,summaryStore,summarized] using run_sequence _ _ _ _ _ _ _ (run z) tail

theorem summary_values (z : WeightedWire) (rb : ℚ) :
    let v := valAt (summaryStore z rb)
    v (.aux .size)=inputSize z ∧ mExpr.eval v=countTerms z ∧
      v (.aux .valid)=(allWeights z rb).toNat ∧ gExpr.eval v=gap z ∧ 0<gExpr.den.eval v := by
  let b := summarized z rb; let s := summaryStore z rb; let v := valAt s
  have num (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  have lo : (slots false).eval v=z.2.2.2.1.value := by
    refine ratio_expression_fraction (WordExpr.input (Reg.aux Aux.signA)) (WordExpr.input (Reg.aux Aux.numA)) (WordExpr.input (Reg.aux Aux.denA)) v z.2.2.2.1 ?_ ?_ ?_
    · change value [z.2.2.2.1.negative]=_; cases z.2.2.2.1.negative <;> rfl
    · exact num z.2.2.2.1.numerator
    · exact num z.2.2.2.1.denominator
  have hi : (slots true).eval v=z.2.2.2.2.value := by
    refine ratio_expression_fraction (WordExpr.input (Reg.aux Aux.signB)) (WordExpr.input (Reg.aux Aux.numB)) (WordExpr.input (Reg.aux Aux.denB)) v z.2.2.2.2 ?_ ?_ ?_
    · change value [z.2.2.2.2.negative]=_; cases z.2.2.2.2.negative <;> rfl
    · exact num z.2.2.2.2.numerator
    · exact num z.2.2.2.2.denominator
  have dl : 0<(slots false).den.eval v := by change 0<value (payload z.2.2.2.1.denominator).reverse; rw [num]; exact z.2.2.2.1.positive
  have dh : 0<(slots true).den.eval v := by change 0<value (payload z.2.2.2.2.denominator).reverse; rw [num]; exact z.2.2.2.2.positive
  refine ⟨HeaderStage.value_of_binary_size _,?_,?_,?_,Nat.mul_pos dh dl⟩
  · change value (payload (liftedSingles z.2.1).length).reverse+value (payload z.2.2.1.length).reverse=_
    simp [num,liftedSingles,countTerms]
  · change value [allWeights z rb]=_; cases allWeights z rb <;> rfl
  · change ((slots true).add (slots false).swap).eval v=gap z
    rw [ratio_expression_addition (slots true) (slots false).swap v dh dl,ratio_expression_negation,lo,hi]; simp [gap,sub_eq_add_neg]

theorem cap_matches (z : WeightedWire) (rb rg : ℚ) (valid : WeightReader.labelsValid z) :
    (allWeights z rb && (decide (0<gap z) && decide (8*(countTerms z:ℚ)≤9*inputSize z*(rb+rg)*gap z)))=
      admissibleWeights z (inputSize z) rb rg := by
  obtain ⟨n,xs,ys,lo,hi⟩ := z
  obtain ⟨us,vs⟩ := valid
  simp only [List.all_eq_true,WeightReader.okSingle,WeightReader.okPair,decide_eq_true_eq] at us vs
  apply Bool.eq_iff_iff.mpr
  simp only [allWeights,firstOK,liftedSingles,List.all_map,Function.comp_def,weightOK,admissibleWeights,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,countTerms,gap,Nat.cast_add]
  constructor
  · rintro ⟨⟨one,two⟩,g,cap⟩; exact ⟨⟨⟨g,cap⟩,fun x hx => ⟨us x hx,one x hx⟩⟩,fun x hx => ⟨(vs x hx).1,(vs x hx).2.1,(vs x hx).2.2,two x hx⟩⟩
  · rintro ⟨⟨cap,one⟩,two⟩; exact ⟨⟨fun x hx => (one x hx).2,fun x hx => (two x hx).2.2.2⟩,cap⟩

end HYM072.WeightSummary
