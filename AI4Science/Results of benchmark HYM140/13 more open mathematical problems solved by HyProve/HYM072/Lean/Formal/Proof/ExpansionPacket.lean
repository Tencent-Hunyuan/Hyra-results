import Formal.ExpansionPacket
import Formal.Proof.ExpansionLists
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

private theorem label_copies {α : Type} (f : α → Bits) (u : α) (k : ℕ) :
    (List.replicate k u).flatMap f=copiesOf (f u) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.flatMap_cons,ih,copiesOf,List.flatten_cons]

theorem expanded_single_fields (xs : List (Fraction × ℕ)) (s : ℕ) :
    expandedCount s (liftedSingles xs)=(repeatedLabels s xs).length ∧
    expandedBytes false s (liftedSingles xs)=(repeatedLabels s xs).flatMap intField.write := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons e xs ih =>
    rcases e with ⟨q,u⟩
    obtain ⟨count,bytes⟩ := ih
    constructor
    · change repeats s q.value+expandedCount s (liftedSingles xs)=(List.replicate _ u++repeatedLabels s xs).length
      rw [List.length_append,List.length_replicate,count]
    · change copiesOf (uint u++[]) _++expandedBytes false s (liftedSingles xs)=(List.replicate _ u++repeatedLabels s xs).flatMap _
      rw [List.flatMap_append,label_copies,bytes,List.append_nil]; rfl

theorem expanded_pair_fields (xs : List Entry) (s : ℕ) :
    expandedCount s xs=(repeatedLabels s xs).length ∧ expandedBytes true s xs=(repeatedLabels s xs).flatMap edgeField.write := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨count,bytes⟩ := ih
    constructor
    · change repeats s e.1.value+expandedCount s xs=(List.replicate _ e.2++repeatedLabels s xs).length
      rw [List.length_append,List.length_replicate,count]
    · change copiesOf (labelBytes true e.2) _++expandedBytes true s xs=(List.replicate _ e.2++repeatedLabels s xs).flatMap _
      rw [List.flatMap_append,label_copies,bytes]; rfl

private theorem packet_result (z : WeightedWire) (rb : ℚ) :
    ∃ t,straightEval packetProgram (clean (endRight z rb) (thresholds z) [])=some t ∧
    t (.aux .out)=false::expandedBody z ∧ value (t .count)=max (inputSize z) 2 ∧ t (.aux .tmp)=[] ∧ t (.aux .label)=[true] := by
  let st := clean (endRight z rb) (thresholds z) []
  let s := outputScale z
  let l := liftedSingles z.2.1
  let r := z.2.2.1
  have num (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  have hl : value (st (.aux .singles))=expandedCount s l := num _
  have hr : value (st (.aux .total))=expandedCount s r := num _
  have left : st (.aux .leftOut)=(expandedBytes false s l).reverse := rfl
  have right : st (.aux .rightOut)=(expandedBytes true s r).reverse := rfl
  have tail : st (.aux .threshold)=shiftedFields z := rfl
  have empty : st (.aux .tmp)=[] := rfl
  have sz : value (st (.aux .size))=inputSize z := HeaderStage.value_of_binary_size _
  change ∃ t,straightEval packetProgram st=some t ∧ _
  simp only [straightEval,packetProgram,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,
    WordExpr.eval,WordExpr.digits,bind,Option.bind_some,pure,Option.some.injEq,exists_eq_left']
  refine ⟨?_,?_,rfl,rfl⟩
  · obtain ⟨cl,bl⟩ := expanded_single_fields z.2.1 s
    obtain ⟨cr,br⟩ := expanded_pair_fields r s
    simp [Function.update,prefixed,left,right,hl,hr,empty,tail,expandedBody,Field.list,cl,bl,cr,br,s,l,r,List.append_assoc]
  · simp only [Function.update_self,(kernel_value_and_size ..).1]
    change value (st (.aux .size))+(value (WordExpr.numeral (I:=R) 2 |>.digits _) - value (st (.aux .size)))=_
    rw [sz,digits_eval,numeral_eval]; omega

private theorem ones (k : ℕ) : copiesOf [true] k=List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [copiesOf,List.replicate_succ] using ih

theorem expanded_wire_writer (z : WeightedWire) :
    occField.write (expandedWire z (inputSize z))=unarySize (max (inputSize z) 2)++expandedBody z := by
  have n := (weighted_raw_counts _ z (decode_written weighted_codec z)).1
  change z.1≤ inputSize z at n
  simp [expandedWire,expandedBody,outputScale,countTerms,gap,occField,instanceField,Field.pair,unaryField,fracField,shiftedFields,
    max_eq_right n,List.append_assoc]

theorem expansion_packet_program : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (z : WeightedWire) (rb : ℚ) (B : ℕ),
    inputSize z≤B → (∀ i,(clean (endRight z rb) (thresholds z) [] i).length≤B) →
    ∃ t,Runs a (clean (endRight z rb) (thresholds z) []) t (P.eval B) ∧
      t (.aux .out)=occField.write (expandedWire z (inputSize z)) := by
  obtain ⟨head,H,write⟩ := straight_program packetProgram
  obtain ⟨loop,F,prepend⟩ := repeated_word_program (.count:R) (.aux .label) (.aux .tmp) (.aux .out) (by decide)
  let U := Polynomial.X+H+2
  refine ⟨head.seq loop,H+F.comp U,?_⟩
  intro z rb B size width
  obtain ⟨t,eq,out,k,tmp,src⟩ := packet_result z rb
  have a := write _ t B width eq
  have wt (i : R) : (t i).length≤U.eval B := (stack_width_after a width i).trans (by simp [U,eval_add])
  have cap : value (t .count)≤U.eval B := by rw [k]; simp [U,eval_add]; omega
  have b := prepend t _ wt cap tmp
  refine ⟨_,by simpa only [eval_add,eval_comp] using run_sequence _ _ _ _ _ _ _ a b,?_⟩
  rw [expanded_wire_writer]
  simp [repeatedStore,Function.update,src,out,k,ones,unarySize,List.append_assoc]

end HYM072.WeightSummary
