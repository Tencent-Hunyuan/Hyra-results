import Formal.SignedSettings
import Formal.Proof.SignedBudget
import Formal.Proof.PinSettings
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

private theorem inputs_values (z : WeightedWire) (w : Bits) :
    let b := Function.update (massBase z) .scale w
    let v := valAt (clean b (thresholds z) [])
    (∀ i,0<(params i).den.eval v) ∧ (params 0).eval v=z.2.2.1.length ∧
    (params 1).eval v=absSum z.2.1+absSum z.2.2.1 ∧ (params 2).eval v=z.2.2.2.1.value ∧
    (params 3).eval v=z.2.2.2.2.value ∧ (params 4).eval v=negativeSum z.2.2.1 ∧
    (params 5).eval v=value w := by
  let b := Function.update (massBase z) .scale w
  let v := valAt (clean b (thresholds z) [])
  obtain ⟨d,m,n⟩ := full_sums z
  have slot (q : Fraction) (s num den : Aux) (hs : b s=[q.negative]) (hn : b num=wordNat q.numerator)
      (hd : b den=wordNat q.denominator) :
      (RatioExpr.fraction (WordExpr.input (Reg.aux s:R)) (.input (.aux num)) (.input (.aux den))).eval v=q.value ∧ 0<value (b den) := by
    refine ⟨ratio_expression_fraction _ _ _ _ _ ?_ ?_ ?_,?_⟩
    · change value (b s)=_; rw [hs]; cases q.negative <;> rfl
    · change value (b num)=_; rw [hn,canonical_nat_value]
    · change value (b den)=_; rw [hd,canonical_nat_value]
    · rw [hd,canonical_nat_value]; exact q.positive
  have l := slot z.2.2.2.1 .signA .numA .denA rfl rfl rfl
  have h := slot z.2.2.2.2 .signB .numB .denB rfl rfl rfl
  have ud : 0<value (b .total) := by change 0<value (wordNat (complete z).den); rwa [canonical_nat_value]
  have nd (e : WordExpr R) : 0<(RatioExpr.ofWord e).den.eval v := by change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
  have rat (a : Aux) (k : ℕ) (he : b a=wordNat k) : (unsignedRatio a .total).eval v=(k:ℚ)/(complete z).den := by
    change ((value (b a):ℚ)-(WordExpr.numeral 0).eval v)/value (wordNat (complete z).den)=_
    rw [he,canonical_nat_value,canonical_nat_value,numeral_eval]; norm_num
  dsimp only
  refine ⟨?_,?_,(rat _ _ rfl).trans m,l.1,h.1,(rat _ _ rfl).trans n,?_⟩
  · intro i; unfold params; split_ifs <;> first | exact nd _ | exact ud | exact l.2 | exact h.2
  · change (RatioExpr.ofWord _).eval v=_
    rw [ratio_expression_natural]
    change (value (wordNat z.2.2.1.length):ℚ)=_; rw [canonical_nat_value]
  · change (RatioExpr.ofWord _).eval v=_
    rw [ratio_expression_natural]; rfl

theorem scale_word_value (z : WeightedWire) :
    scaleWord.eval (valAt (clean (massBase z) (thresholds z) []))=scaleAt z := by
  have rules := inputs_values z (massBase z .scale)
  rw [Function.update_eq_self] at rules
  obtain ⟨ds,c,m,a,b,_⟩ := rules
  let v := valAt (clean (massBase z) (thresholds z) [])
  change (params 0).eval v=_ at c
  change (params 1).eval v=_ at m
  change (params 2).eval v=_ at a
  change (params 3).eval v=_ at b
  obtain ⟨den,eq⟩ := compiled_rational_formula params v ds scaleFormula
  have e := (ceiling_words _ _ den).trans (congrArg (fun q : ℚ => ⌈q⌉₊) eq)
  simp only [scaleFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,c,m,a,b] at e
  let k := (formulaWords params scaleFormula).ceilWord.eval v
  change k+(decide (k<(WordExpr.numeral 1).eval v)).toNat=_
  have identity (u : ℕ) : u+(decide (u<1)).toNat=max 1 u := by cases u <;> simp
  rw [numeral_eval,identity]
  unfold scaleAt signedScale; congr 1
  simpa [k,scaleFormula,OffsetFormula.div,OffsetFormula.sub,v,WeightSummary.gap,div_eq_mul_inv,sub_eq_add_neg] using e

theorem read_signed_scale (z : WeightedWire) :
    straightEval setScale (clean (massBase z) (thresholds z) [])=some (clean (scaledBase z) (thresholds z) []) := by
  unfold setScale; rw [store_uint_evaluation]
  have h := scale_word_value z
  change scaleWord.eval (fun i => value (clean (massBase z) (thresholds z) [] i))=_ at h
  rw [h]; congr 1; funext i; cases i with
  | aux j => cases j <;> rfl
  | _ => rfl

theorem signed_limits_encoded (z : WeightedWire) (upper : Bool) :
    let s := clean (scaledBase z) (thresholds z) []
    (limitWords upper).layout.write s=(fracLimit z upper).bits ∧ (fracLimit z upper).value=
      (if upper then z.2.2.2.2.value-shiftedAt z-WeightSummary.gap z/4 else z.2.2.2.1.value-shiftedAt z+WeightSummary.gap z/4) := by
  let s := clean (scaledBase z) (thresholds z) []
  let v := valAt s
  obtain ⟨ds,_,_,a,b,n,w⟩ := inputs_values z (wordNat (scaleAt z))
  change (params 2).eval v=_ at a
  change (params 3).eval v=_ at b
  change (params 4).eval v=_ at n
  change (params 5).eval v=_ at w
  rw [canonical_nat_value] at w
  obtain ⟨den,e⟩ := compiled_rational_formula params v ds (limitFormula upper)
  change 0<(limitWords upper).den.eval (fun i => value (s i)) at den
  unfold fracLimit PinArithmetic.outputFraction
  rw [dif_pos den]
  obtain ⟨bits,eq⟩ := fraction_expression_encoding (limitWords upper) s den
  refine ⟨bits,eq.trans (e.trans ?_)⟩
  cases upper <;> simp [limitFormula,OffsetFormula.value,OffsetFormula.sq,OffsetFormula.div,OffsetFormula.sub,a,b,n,w,shiftedAt,WeightSummary.gap] <;> ring

theorem start_signed_output (z : WeightedWire) :
    straightEval beginEmit (clean (scaledBase z) (thresholds z) [])=
      some (clean (emitBase z) ((fieldsIn z).flatMap (code false)++rightSection z) (wordNat (fieldsIn z).length)) := by
  have l := (signed_limits_encoded z false).1
  have h := (signed_limits_encoded z true).1
  have split : scaledBase z .source=uint (fieldsIn z).length++((fieldsIn z).flatMap (code false)++rightSection z) := split_fields z
  simp only [beginEmit,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,FieldLayout.write,
    l,h,clean,Function.update_self,Function.update_of_ne (by decide : (Reg.aux Aux.source:R)≠.aux .threshold),
    Function.update_of_ne (by decide : (Reg.aux Aux.source:R)≠.aux .leftOut),Function.update_of_ne (by decide : (Reg.aux Aux.source:R)≠.aux .rightOut),Function.update_of_ne (by decide : (Reg.aux Aux.source:R)≠.aux .label),Function.update_of_ne (by decide : (Reg.aux Aux.source:R)≠.aux .out),Function.update_of_ne (by decide : (Reg.aux Aux.source:R)≠.aux .total),split,read_uint_code,Option.map_some,replacePair,bind,Option.bind_some,pure]
  congr 1; funext i; cases i with
  | aux j => cases j <;> rfl
  | _ => rfl

end HYM072.SignedTotals
