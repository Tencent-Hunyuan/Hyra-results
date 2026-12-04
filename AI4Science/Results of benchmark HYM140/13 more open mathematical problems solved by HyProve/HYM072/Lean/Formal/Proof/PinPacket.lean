import Formal.PinPacket
import Formal.Proof.PinCells
import Formal.Proof.OptionalAction
import Formal.Proof.RepeatWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightSummary WeightedRecords Polynomial

theorem pin_wire_bytes (z : WeightedWire) (L : ℕ) :
    weightedField.write (encodedOutput z L)=
      unarySize (if numActive z=0 then z.1 else z.1+numActive z+inputSize z)++
      (if numActive z=0 then sectionBytes z else pinBody z L) := by
  by_cases h : numActive z=0
  · simp only [encodedOutput,h,ite_true]; rfl
  simp only [encodedOutput,h,ite_false]
  have left : (keptFields z).flatMap WeightReader.singles.write=leftBytes (fieldsIn z) := by
    simp [keptFields,leftBytes,List.flatMap_map,WeightReader.singles,Field.pair,intField,fracField,
      Function.comp_def,code,labelBytes]
    apply congrArg (fun f => (singles (fieldsIn z)).flatMap f); funext e; simp [code,labelBytes]
  have pins : (pinFields z.1 (weightAt z L) (numActive z)).flatMap WeightReader.singles.write=pinPrefix z.1 (weightAt z L) (numActive z) := by
    simp [pinFields,pinPrefix,List.flatMap_map,WeightReader.singles,Field.pair,intField,fracField,pinCell,Function.comp_def]
    rfl
  have a : (keptFields z++pinFields z.1 (weightAt z L) (numActive z)).length=2*numActive z := by
    simp [keptFields,pinFields,numActive,two_mul]
  have d : (crossBonds z).length=numActive z := by simp [crossBonds,numActive]
  have c : (crossBonds z).flatMap WeightReader.pairs.write=crossBytes z.1 (fieldsIn z) := rfl
  change unarySize _++(WeightReader.singles.list.write _++(WeightReader.pairs.list.write _++(_++_)))=_
  simp only [Field.list,a,List.flatMap_append,left,pins,pinBody,List.length_append,d,c,← pair_record_bytes,List.append_assoc,newLimits]
  rfl

private def outExpr (s : Store R) :=
  uint (2*value (s (.aux .total)))++(s (.aux .leftOut)).reverse++
  uint (value (s (.aux .pairs))+value (s (.aux .total)))++(s (.aux .label)).reverse++
  (s (.aux .rightOut)).reverse++s (.aux .threshold)
private def emptyExpr : WordExpr R := .bin .lt (.input (.aux .total)) (.numeral 1)

private theorem collect (s : Store R) (tmp : s (.aux .tmp)=[]) :
    ∃ t,straightEval collectBody s=some t ∧ t (.aux .out)=outExpr s ∧ t .count=emptyExpr.digits s ∧ t (.aux .tmp)=[] ∧
    t (.aux .size)=s (.aux .size) ∧ t (.aux .times)=s (.aux .times) ∧ t (.aux .total)=s (.aux .total) ∧ t (.aux .source)=s (.aux .source) := by
  simp only [collectBody,prependCount,List.cons_append,List.nil_append,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,
    FieldLayout.write,bind,Option.bind_some,pure,Option.some.injEq,exists_eq_left']
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp [outExpr,WordExpr.digits,WordExpr.eval,Operation.apply,numeral_eval,Function.update,prefixed,tmp,List.append_assoc]
  · apply comparison_digits _ _ _ (decide (value (s (.aux .total))<1)) ?_ |>.trans
    · symm; apply comparison_digits; simp [emptyExpr,WordExpr.eval,Operation.apply,numeral_eval]
    · simp [WordExpr.eval,Operation.apply,numeral_eval,Function.update,prefixed]

private theorem output_state (z : WeightedWire) (L : ℕ) :
    let s := clean (finished z L) (thresholds z) []
    outExpr s=pinBody z L ∧ value (s (.aux .total))=numActive z ∧
    value (s (.aux .size))=inputSize z ∧ value (s (.aux .times))=z.1 ∧ s (.aux .source)=sectionBytes z := by
  let s := clean (finished z L) (thresholds z) []
  have total : value (s (.aux .total))=numActive z := canonical_nat_value _
  have pairs : value (s (.aux .pairs))=z.2.2.1.length := canonical_nat_value _
  refine ⟨?_,total,HeaderStage.value_of_binary_size _,canonical_nat_value _,rfl⟩
  change outExpr s=_
  have l : s (.aux .leftOut)=(pinPrefix z.1 (weightAt z L) (numActive z)).reverse++((leftBytes (fieldsIn z)).reverse++[]) := rfl
  have a : s (.aux .label)=(z.2.2.1.flatMap (code true)).reverse++[] := rfl
  have b : s (.aux .rightOut)=(crossBytes z.1 (fieldsIn z)).reverse++[] := rfl
  have th : s (.aux .threshold)=newLimits z L := rfl
  simp [outExpr,pinBody,total,pairs,l,a,b,th,List.append_assoc]

private theorem restore (t : Store R) (m B : ℕ) (valueC : t .count=[decide (m=0)]) (width : ∀ i,(t i).length≤B)
    (a : Action R) (F : Polynomial ℕ) (run : Implements a (straightEval recoverBody) F) :
    let wiped := Function.update t .count []
    let last := if m=0 then Function.update wiped (.aux .out) (t (.aux .source)) else wiped
    Runs (a.counted .count) t last ((12+2*(F+36)).eval B) := by
  let s := Function.update t .count []
  let u := Function.update s (.aux .out) (t (.aux .source))
  have ww (i : R) : (s i).length≤B := by by_cases k : i=.count <;> simp [s,Function.update,k,width]
  have next : Runs a s u (F.eval B) := run _ _ _ ww (by rfl)
  simpa only [Bool.decide_coe,decide_eq_true_eq,optionalCost] using optional_action a .count t u (decide (m=0)) F B valueC next

private theorem ones (n : ℕ) : copiesOf [true] n=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [copiesOf,List.replicate_succ] using ih

theorem pin_packet_writer : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (z : WeightedWire) (L B : ℕ),
    (∀ i,(clean (finished z L) (thresholds z) [] i).length≤B) → inputSize z≤B →
    ∃ t,Runs a (clean (finished z L) (thresholds z) []) t (P.eval B) ∧ t (.aux .out)=weightedField.write (encodedOutput z L) := by
  obtain ⟨front,F,pack⟩ := straight_program collectBody
  obtain ⟨sel,G,pick⟩ := straight_program recoverBody
  obtain ⟨head,H,unary⟩ := straight_program startUnary
  obtain ⟨loop,J,push⟩ := repeated_word_program (.count:R) (.aux .label) (.aux .tmp) (.aux .out) (by decide)
  let U := Polynomial.X+F
  let C : Polynomial ℕ := 12+2*(G+36)
  let V := U+C.comp U
  let W := V+H.comp V+3*Polynomial.X
  refine ⟨((front.seq (sel.counted .count)).seq head).seq loop,F+C.comp U+H.comp V+J.comp W,?_⟩
  intro z L B width size
  let m := numActive z
  let s := clean (finished z L) (thresholds z) []
  obtain ⟨out,num,N,nodes,source⟩ := output_state z L
  obtain ⟨t,te,to',flag,tmp,N',n',m',src⟩ := collect s rfl
  have p := pack s t B width te
  have wt (i : R) : (t i).length≤U.eval B := by simpa only [U,eval_add,eval_X] using stack_width_after p width i
  have tag : t .count=[decide (m=0)] := by
    rw [flag]; apply comparison_digits; change (decide (value (s (.aux .total))<(WordExpr.numeral (I:=R) 1).eval _)).toNat=_
    rw [numeral_eval,show value (s (.aux .total))=m from num]; simp
  let y := Function.update t .count []
  let u := if m=0 then Function.update y (.aux .out) (t (.aux .source)) else y
  have g := restore t m _ tag wt sel G pick
  have wu (i : R) : (u i).length≤V.eval B := by simpa only [u,y,V,C,eval_add,eval_comp,eval_mul,eval_ofNat] using stack_width_after g wt i
  let nodesOut := if m=0 then z.1 else z.1+m+inputSize z
  let body := if m=0 then sectionBytes z else pinBody z L
  have result : u (.aux .out)=body := by
    by_cases k : m=0
    · simpa only [u,body,if_pos k,Function.update_self] using src.trans source
    · change (if m=0 then _ else y) (.aux .out)=(if m=0 then _ else _)
      rw [if_neg k,if_neg k]; exact to'.trans out
  have n : value (u (.aux .times))=z.1 := by unfold u; split <;> exact (congrArg value n').trans nodes
  have v : value (u (.aux .total))=m := by unfold u; split <;> exact (congrArg value m').trans num
  have total : value (u (.aux .size))=inputSize z := by unfold u; split <;> exact (congrArg value N').trans N
  have clear : u (.aux .tmp)=[] := by unfold u; split <;> exact tmp
  have tally : nodeWord.eval (valAt u)=nodesOut := by
    change value (u (.aux .times))+(value (u (.aux .total))+value (u (.aux .size))*(decide ((WordExpr.numeral (I:=R) 0).eval _ < value (u (.aux .total)))).toNat)=_
    rw [n,v,total,numeral_eval]; by_cases k : m=0 <;> simp [nodesOut,k,Nat.pos_of_ne_zero,Nat.add_assoc]
  let r := Function.update (Function.update u (.aux .out) (false::u (.aux .out))) (.aux .label) [true]
  let last := Function.update r .count (nodeWord.digits r)
  have h := unary u last _ wu (by rfl)
  have nval : value (last .count)=nodesOut := by
    change value (nodeWord.digits r)=_; rw [digits_eval]; exact tally
  obtain ⟨nb,lt⟩ := weighted_raw_counts _ z (decode_written weighted_codec _)
  change z.1≤ inputSize z at nb; change z.2.1.length+z.2.2.1.length≤ inputSize z at lt
  have ml : m≤z.2.1.length := by simpa [m,numActive,singles,fieldsIn,liftedSingles] using List.length_filter_le active (fieldsIn z)
  have cap : nodesOut≤3*B := by unfold nodesOut; split <;> omega
  have wl (i : R) : (last i).length≤W.eval B := by
    have q := stack_width_after h wu i
    exact q.trans (by simp [W,eval_add,eval_comp])
  have a := push last _ wl (nval ▸ cap.trans (by simp [W,eval_add,eval_mul])) clear
  refine ⟨_,by simpa only [eval_add,eval_comp,C,eval_mul,eval_ofNat] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ p g) h) a,?_⟩
  rw [pin_wire_bytes]
  change (copiesOf [true] (value (last .count))).reverse++(false::u (.aux .out))=unarySize nodesOut++body
  rw [ones,nval,result]; simp [unarySize,List.append_assoc]

end HYM072.PinRows
