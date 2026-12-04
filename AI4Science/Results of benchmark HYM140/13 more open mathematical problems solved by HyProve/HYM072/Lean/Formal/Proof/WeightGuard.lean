import Formal.WeightGuard
import Formal.Proof.WeightFields
import Formal.Proof.BitGuard
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open WeightedRecords RegisterAction BitArithmetic Encoding Polynomial Turing

private theorem cap_eval (D : RatioExpr R) (z : WeightedWire) (rb rg : ℚ) :
    let v := valAt (summaryStore z rb);
    ∀
    (dv : D.eval v=rb+rg) (dd : 0<D.den.eval v),
    (capWord D).eval v=(allWeights z rb && (decide (0<gap z) && decide (8*(countTerms z:ℚ)≤9*inputSize z*(rb+rg)*gap z))).toNat := by
  dsimp only; intro dv dd
  let v := valAt (summaryStore z rb)
  obtain ⟨size,m,flag,g,gd⟩ := summary_values z rb
  let a := RatioExpr.ofWord (WordExpr.bin .mul (.numeral 8) mExpr)
  let b := RatioExpr.ofWord (WordExpr.bin .mul (.numeral 9) (.input (Reg.aux Aux.size)))
  have ad : 0<a.den.eval v := by simp [a,RatioExpr.ofWord,numeral_eval]
  have bd : 0<b.den.eval v := by simp [b,RatioExpr.ofWord,numeral_eval]
  have k := le_test_value a ((b.mul D).mul gExpr) v ad (Nat.mul_pos (Nat.mul_pos bd dd) gd)
  have ae : a.eval v=8*(countTerms z:ℚ) := by rw [ratio_expression_natural]; simp [WordExpr.eval,Operation.apply,numeral_eval,v,m]
  have be : b.eval v=9*(inputSize z:ℚ) := by rw [ratio_expression_natural]; simp [WordExpr.eval,Operation.apply,numeral_eval,v,size]
  rw [ae,ratio_expression_product,ratio_expression_product,be,dv,g] at k
  have positive := positive_test_value gExpr v gd
  rw [g] at positive
  have sub := and_word_eval _ _ v _ _ positive k
  exact and_word_eval (WordExpr.input (Reg.aux Aux.valid)) _ v _ _ flag sub

private theorem active_labels (z : WeightedWire) (N : ℕ) (rb rg : ℚ) (h : admissibleWeights z N rb rg=true) : WeightReader.labelsValid z := by
  obtain ⟨n,xs,ys,a,b⟩ := z
  simp only [admissibleWeights,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  constructor <;> simp only [List.all_eq_true,WeightReader.okSingle,WeightReader.okPair,decide_eq_true_eq]
  · exact fun x hx => (h.1.2 x hx).1
  · exact fun x hx => ⟨(h.2 x hx).1,(h.2 x hx).2.1,(h.2 x hx).2.2.1⟩

theorem exact_weight_guard (RB RG : Polynomial ℚ) (bc : nonnegativeCoeffs RB) (gc : nonnegativeCoeffs RG) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => [permitted RB RG w])) := by
  obtain ⟨scan,H,summary⟩ := weighted_summary_program RB bc
  have dc : nonnegativeCoeffs (RB+RG) := fun i => by rw [coeff_add]; exact add_nonneg (bc i) (gc i)
  obtain ⟨n,d,hd,rep⟩ := rational_polynomial_words (RB+RG) dc (Reg.aux Aux.size)
  let D : RatioExpr R := rationalExpr n d
  obtain ⟨step,F,compile⟩ := straight_program ([.assign (.aux .out) (capWord D)] : List (Instruction R))
  let I := {z : WeightedWire // WeightReader.labelsValid z}
  let enc := fun z : I => weightedField.write z.val
  let f := fun z : I => [admissibleWeights z.val (enc z).length (RB.eval ((enc z).length:ℚ)) (RG.eval ((enc z).length:ℚ))]
  obtain ⟨core,⟨cm⟩,out⟩ := compiled_register_action (scan.seq step) .text (.aux .out) enc f (H+F.comp (Polynomial.X+H)) (by
    intro u; let z := u.val; let N := inputSize z; let rb := RB.eval (N:ℚ); let rg := RG.eval (N:ℚ); let s := summaryStore z rb
    have init (i : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) i).length≤N := by cases i <;> simp [N,inputSize,Function.update]
    have a := summary z
    have dv : D.eval (valAt s)=rb+rg := by
      have len : valAt s (.aux .size)=N := (summary_values z rb).1
      simpa only [D,eval_add,len,rb,rg] using rep (valAt s)
    have dd : 0<D.den.eval (valAt s) := by simpa [D,rationalExpr,numeral_eval] using hd
    have numeric := cap_eval D z rb rg dv dd
    have bit : (capWord D).digits s=[admissibleWeights z N rb rg] := by
      apply comparison_digits
      change (capWord D).eval (valAt s)=_
      rw [numeric,cap_matches z rb rg u.property]
    let t := Function.update s (.aux .out) ((capWord D).digits s)
    have run := compile s t _ (stack_width_after a init) (by rfl)
    exact ⟨_,by simpa only [eval_add,eval_comp,eval_X,N,inputSize] using run_sequence _ _ _ _ _ _ _ a run,by simpa [t,enc,f,z,N,inputSize,rb,rg] using bit⟩)
  obtain ⟨parser⟩ := WeightReader.weighted_syntax_machine
  obtain ⟨guard⟩ := BitGuard.conditional_function (fun w => (WeightReader.data w).isSome) core [false] parser cm
  have eq : (fun w => if (WeightReader.data w).isSome then core w else [false])=(fun w => [permitted RB RG w]) := by
    funext w; cases chk : WeightReader.data w with
    | some z =>
      obtain ⟨read,valid⟩ := (WeightReader.data_iff w z).mp chk
      have bytes := decode_exact weighted_exact _ _ read
      simp only [Option.isSome_some,ite_true,permitted,read,Option.any_some]; rw [bytes]; exact out ⟨z,valid⟩
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false,permitted]
      cases read : weightedField.decode w with
      | none => rfl
      | some z =>
        simp only [Option.any_some,List.cons.injEq,and_true]
        apply Eq.symm; apply Bool.eq_false_iff.mpr; intro pass
        have full := (WeightReader.data_iff w z).mpr ⟨read,active_labels _ _ _ _ pass⟩
        rw [chk] at full; contradiction
  exact ⟨eq ▸ guard⟩

end HYM072.WeightSummary
