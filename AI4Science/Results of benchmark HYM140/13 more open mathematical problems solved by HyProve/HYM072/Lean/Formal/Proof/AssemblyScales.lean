import Formal.AssemblyScales
import Formal.Proof.OccurrenceReaderMachine
import Formal.Proof.OccurrenceSize
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles Polynomial

theorem bank_natural_writer (e : WordExpr R) (d : Public) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    (∀ i,(start b i).length≤B) → Runs a (start b) (start (Function.update b d (wordNat (e.eval (vbank b))))) (P.eval B) := by
  obtain ⟨a,P,apply⟩ := straight_program (storeUInt .tmp (.slot d : R) (by decide +revert) e)
  refine ⟨a,P,?_⟩; intro b B width; apply apply _ _ _ width
  rw [store_uint_evaluation]; congr 1; funext i; cases i with
  | slot k => by_cases h : k=d <;> simp [start,state,Function.update,h,vbank] <;> rfl
  | _ => rfl

theorem bank_dyadic_writer (x : RatioExpr R) (d : Public) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    0<x.den.eval (vbank b) → (∀ i,(start b i).length≤B) → tolerancePower (x.eval (vbank b))≤B →
    Runs a (start b) (start (Function.update b d (dyadicWord (tolerancePower (x.eval (vbank b)))))) (P.eval B) := by
  obtain ⟨a,P,first⟩ := dyadic_precision_register x .clock .tmp .clock (by decide) (by decide)
  obtain ⟨c,Q,second⟩ := binary_power_register (.clock:R) (.slot d) (by intro h; cases h)
  refine ⟨a.seq c,P+Q.comp (Polynomial.X+P),?_⟩; intro b B den width cap
  let k := tolerancePower (x.eval (vbank b))
  let mid := Function.update (start b) .clock k.bits
  have f : Runs a (start b) mid (P.eval B) := by
    have h := first (start b) B den width
    have eq : Function.update (Function.update (Function.update (start b) .clock []) .tmp []) .clock k.bits=mid := by
      funext i; cases i <;> rfl
    rwa [←eq]
  have num : value (mid .clock)=k := HeaderStage.value_of_binary_size _
  have s := second mid (B+P.eval B) (WeightedRecords.stack_width_after f width) (num ▸ (cap.trans (Nat.le_add_right _ _)))
  rw [num] at s
  have eq : Function.update (Function.update mid .clock []) (.slot d) (List.replicate k false++[true])=
      start (Function.update b d (dyadicWord k)) := by
    funext i; cases i with
    | slot j => by_cases h : j=d <;> simp [mid,start,state,Function.update,h,dyadicWord]
    | _ => rfl
  rw [eq] at s
  simpa only [eval_add,eval_comp,eval_X,k] using run_sequence _ _ _ _ _ _ _ f s

theorem argument_values (z : OccWire) (b : Bank) (same : ∀ i : Basic,b (key i)=collected z (key i)) :
    let v := vbank b
    (∀ i,0<(arguments i).den.eval v) ∧ (arguments 0).eval v=(N z:ℚ) ∧
    (arguments 1).eval v=(z.2.1.length:ℚ) ∧ (arguments 2).eval v=(z.2.2.1.length:ℚ) ∧
    (arguments 3).eval v=sourceGap z ∧ (arguments 4).eval v=(value (b (workKey .k)):ℚ) ∧
    (arguments 5).eval v=(value (b (workKey .power)):ℚ) := by
  dsimp only
  have srcVal (i : Basic) : vbank b (atKey i)=value (collected z (key i)) := congrArg value (same i)
  have thr (q : Bool) :
      let f := if q then z.2.2.2.2 else z.2.2.2.1
      (thresholdRatio q).eval (vbank b)=f.value ∧ 0<(thresholdRatio q).den.eval (vbank b) := by
    have sign (v : Bool) : value [v]=v.toNat := by cases v <;> rfl
    cases q <;> constructor
    all_goals first
      | (apply ratio_expression_fraction <;> change vbank b (atKey _)=_ <;> rw [srcVal]
         · exact sign _
         · exact canonical_nat_value _
         · exact canonical_nat_value _)
      | (change 0<vbank b (atKey _); rw [srcVal]; change 0<value (wordNat _); rw [canonical_nat_value]; exact Fraction.positive _)
  have lo := thr false; have hi := thr true
  have pos : 0<gapRatio.den.eval (vbank b) := Nat.mul_pos hi.2 lo.2
  refine ⟨?_,?_,?_,?_,?_,ratio_expression_natural _ _,ratio_expression_natural _ _⟩
  · intro i; fin_cases i <;> first | exact pos | (change 0<(WordExpr.numeral 1).eval _; rw [numeral_eval]; decide)
  · rw [show arguments 0=RatioExpr.ofWord (.input (atKey .size)) from rfl,ratio_expression_natural]
    change (vbank b (atKey .size):ℚ)=_; rw [srcVal,show value (collected z (key .size))=N z from HeaderStage.value_of_binary_size _]
  · change (RatioExpr.ofWord (.input (atKey .singles))).eval _=_; rw [ratio_expression_natural]
    change (vbank b (atKey .singles):ℚ)=_; rw [srcVal,show value (collected z (key .singles))=z.2.1.length from canonical_nat_value _]
  · change (RatioExpr.ofWord (.input (atKey .pairs))).eval _=_; rw [ratio_expression_natural]
    change (vbank b (atKey .pairs):ℚ)=_; rw [srcVal,show value (collected z (key .pairs))=z.2.2.1.length from canonical_nat_value _]
  · change ((thresholdRatio true).add (thresholdRatio false).swap).eval _=_
    rw [ratio_expression_addition (thresholdRatio true) (thresholdRatio false).swap _ hi.2 lo.2,ratio_expression_negation,hi.1,lo.1]; exact (sub_eq_add_neg ..).symm

theorem precision_exponent_bounds (Q : Polynomial ℕ) (u : admissible Q) :
    let z := u.val
    2^(innerExp z)≤(inverseTolerancePoly Q).eval (N z) ∧ 2^(outerExp z)≤(gridArgumentPoly Q).eval (N z) := by
  let z := u.val
  have counts := (occurrence_wire_counts _ z (decode_written occurrence_codec _)).2.2
  change z.2.1.length+z.2.2.1.length≤N z at counts
  have h := occurrence_size_arguments (N z) Q (sourceGap z) u.property.1 u.property.2
    (by omega : z.2.1.length≤N z) (by omega : z.2.2.1.length≤N z)
  have inner : 1/epsilon z=(2:ℚ)^(innerExp z) := by change 1/(1/(2:ℚ)^(innerExp z))=_; rw [one_div_one_div]
  have le : 1/epsilon z≤(↑((inverseTolerancePoly Q).eval (N z)):ℚ) := h.2.1
  rw [inner] at le
  have tie := (tolerance_power_bounds (200/(epsilon z/(countK z+1)))).2
  have aux : 2*(200/(epsilon z/(countK z+1)))=400/(epsilon z/(countK z+1)) := by ring
  rw [aux] at tie
  have outer : (2:ℚ)^(outerExp z)≤(portSizeArgument (countK z) (epsilon z):ℚ) := tie.trans (Nat.le_ceil _)
  have bound : portSizeArgument (countK z) (epsilon z)≤(gridArgumentPoly Q).eval (N z) := h.2.2.1
  exact ⟨by exact_mod_cast le,(by exact_mod_cast outer : 2^(outerExp z)≤portSizeArgument (countK z) (epsilon z)).trans bound⟩

theorem scale_word_values (z : OccWire) :
    (formulaWords arguments chainCountFormula).ceilWord.eval (vbank (collected z))=countK z ∧
    (0<(formulaWords arguments firstPrecision).den.eval (vbank (withK z)) ∧
      tolerancePower ((formulaWords arguments firstPrecision).eval (vbank (withK z)))=innerExp z) ∧
    (0<(formulaWords arguments secondPrecision).den.eval (vbank (withInner z)) ∧
      tolerancePower ((formulaWords arguments secondPrecision).eval (vbank (withInner z)))=outerExp z) := by
  obtain ⟨h,a,m,M,g,_⟩ := argument_values z (collected z) (fun _ => rfl)
  refine ⟨(occurrence_precision_words _ _ h _ _ _ _ a m M g).1,?_,?_⟩
  · obtain ⟨h,_,m,M,g,k,_⟩ := argument_values z (withK z) (fun _ => rfl)
    have kk : (arguments 4).eval (vbank (withK z))=(countK z:ℚ) := k.trans (by change (value (wordNat _):ℚ)=_; rw [canonical_nat_value])
    obtain ⟨pos,eq⟩ := compiled_rational_formula _ _ h firstPrecision
    refine ⟨pos,congrArg tolerancePower (eq.trans ?_)⟩
    simp [firstPrecision,fieldScaleFormula,power_formula_value,OffsetFormula.value,OffsetFormula.div,chainScale,m,M,g,kk,one_div,div_eq_mul_inv]
  · obtain ⟨h,a,m,M,g,k,d⟩ := argument_values z (withInner z) (fun _ => rfl)
    have kk : (arguments 4).eval (vbank (withInner z))=(countK z:ℚ) := k.trans (by change (value (wordNat _):ℚ)=_; rw [canonical_nat_value])
    have dd : (arguments 5).eval (vbank (withInner z))=1/epsilon z := d.trans (by
      change (value (List.replicate (innerExp z) false++[true]):ℚ)=1/(1/(2:ℚ)^(innerExp z))
      rw [binary_power_value,one_div_one_div,Nat.cast_pow,Nat.cast_ofNat])
    exact ⟨(compiled_rational_formula _ _ h secondPrecision).1,((occurrence_precision_words _ _ h _ _ _ _ a m M g).2 kk).2 dd⟩

theorem occurrence_scale_program (Q : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ u : admissible Q,
    let z := u.val
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (scaled z)) (P.eval (N z)) := by
  obtain ⟨read,A,scan⟩ := occurrence_input_program
  obtain ⟨k,F,ck⟩ := bank_natural_writer (formulaWords arguments chainCountFormula).ceilWord (workKey .k)
  obtain ⟨inner,G,ci⟩ := bank_dyadic_writer (formulaWords arguments firstPrecision) (workKey .power)
  obtain ⟨outer,H,co⟩ := bank_dyadic_writer (formulaWords arguments secondPrecision) (workKey .precision)
  let den : WordExpr R := .bin .mul (.input (work .precision)) (.numeral 512)
  obtain ⟨last,J,cd⟩ := bank_natural_writer den .den
  let U := Polynomial.X+A
  let V := U+F.comp U+inverseTolerancePoly Q
  let W := V+G.comp V+gridArgumentPoly Q
  let Z := W+H.comp W
  refine ⟨(((read.seq k).seq inner).seq outer).seq last,A+F.comp U+G.comp V+H.comp W+J.comp Z,?_⟩
  intro u; let z := u.val; let n := N z
  have sz (i : R) : (Function.update (fun _ => []) src (occField.write z) i).length≤n := by
    by_cases eq : i=src <;> simp [Function.update,eq,n,N]
  have a := scan z
  have wa (i : R) : (start (collected z) i).length≤U.eval n := by simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after a sz i
  have vals := scale_word_values z
  have f := ck _ _ wa
  rw [vals.1] at f
  have wf (i : R) : (start (withK z) i).length≤V.eval n := by
    have h := WeightedRecords.stack_width_after f wa i
    change (start (withK z) i).length≤_ at h
    simp only [V,eval_add,eval_comp]; omega
  obtain ⟨small,big⟩ := precision_exponent_bounds Q u
  have ei : innerExp z≤V.eval n := by
    have t := (Nat.lt_two_pow_self (n:=innerExp z)).le.trans small
    simp only [V,eval_add]; exact t.trans (Nat.le_add_left _ _)
  have g := ci _ _ vals.2.1.1 wf (vals.2.1.2 ▸ ei)
  rw [vals.2.1.2] at g
  have wg (i : R) : (start (withInner z) i).length≤W.eval n := by
    have h := WeightedRecords.stack_width_after g wf i
    change (start (withInner z) i).length≤_ at h
    simp only [W,eval_add,eval_comp]; omega
  have eo : outerExp z≤W.eval n := by
    have t := (Nat.lt_two_pow_self (n:=outerExp z)).le.trans big
    simp only [W,eval_add]; exact t.trans (Nat.le_add_left _ _)
  have h := co _ _ vals.2.2.1 wg (vals.2.2.2 ▸ eo)
  rw [vals.2.2.2] at h
  have wh (i : R) : (start (withOuter z) i).length≤Z.eval n := by
    simpa only [withOuter,Z,eval_add,eval_comp] using WeightedRecords.stack_width_after h wg i
  have d := cd _ _ wh
  have de : den.eval (vbank (withOuter z))=2^(outerExp z+9) := by
    change value (List.replicate (outerExp z) false++[true])*(WordExpr.numeral 512).eval _=_
    rw [binary_power_value,numeral_eval,pow_add]; rfl
  rw [de] at d
  simpa only [eval_add,eval_comp,n,z,scaled] using run_sequence _ _ _ _ _ _ _
    (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ a f) g) h) d

end HYM072.AssemblyInput
