import Formal.DensePacket
import Formal.Proof.DenseLists
import Formal.Proof.RepeatWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem dense_bytes (z : TIMWire) : timField.write z=unarySize z.1++secT z := by
  simp [timField,Field.pair,unaryField,Field.list,fracField,secT,secL,secM,sectionData,limits,List.append_assoc]
theorem dense_counts (z : Input) : z.val.1≤(input z).length ∧ z.val.2.2.2.1.length≤(input z).length := by
  have count (xs : List Fraction) : xs.length≤(xs.flatMap Fraction.bits).length := by
    induction xs with
    | nil => simp
    | cons q xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append,Fraction.bits,List.length_singleton] at *; omega
  have h := count z.val.2.2.2.1
  simp only [input,dense_bytes,unarySize,secT,secL,secM,sectionData,List.length_append,List.length_replicate,List.length_singleton]; omega

private theorem header_eval (z : Input) :
    straightEval header (Function.update (fun _ => []) (.text:R) (input z))=some (clean (base z.val) (secT z.val) []) := by
  have w := dense_bytes z.val
  have bys : secT z.val=uint z.val.1++(z.val.2.1.flatMap Fraction.bits++secL z.val) := by rw [secT,sectionData,z.property.1]
  have leng := congrArg List.length w
  simp only [header,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,FieldLayout.write,
    WordExpr.eval,replacePair,Function.update_self,input,w,Function.update_of_ne (by decide : (Reg.text:R)≠.aux .size),
    Function.update_of_ne (by decide : (Reg.text:R)≠.aux .tmp),read_unary_code,Option.map_some,bind,pure,Option.bind_some,
    bys,read_uint_code]
  congr 1; funext i; cases i with
  | aux k => cases k <;> simp [clean,base,Function.update,prefixed,word_value_unpack,unpack_payload,w,bys,wordNat]
  | _ => simp [clean,Function.update,prefixed,bys]

private theorem bond_header (z : TIMWire) :
    straightEval pairsHeader (clean (b1 z) (secL z) [])=some (clean (b2 z) (secL z) []) := by
  have v : value (b1 z .times)=z.1 := canonical_nat_value _
  simp only [pairsHeader,emit,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,WordExpr.eval,Operation.apply,
    bind,pure,Option.bind_some,Function.update_self]
  congr 1; funext i; cases i with
  | aux j => cases j <;> simp [clean,b2,Function.update,prefixed,v] <;> rfl
  | _ => rfl

private theorem finish_eval (z : TIMWire) :
    straightEval finish (clean (b4 z) (limits z) [])=some (finished z) := by
  simp only [finish,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,pure,Option.bind_some]
  congr 1; funext i; cases i with
  | aux j => cases j <;> rfl
  | _ => rfl

theorem dense_packet_encoding (z : Input) :
    weightedField.write (denseOutput z.val)=unarySize (denseOutput z.val).1++((b4 z.val .leftOut).reverse++limits z.val) := by
  let v := z.val
  have sing (xs : List Entry) : (asField xs).flatMap WeightReader.singles.write=xs.flatMap (code false) := by
    simp only [asField,List.flatMap_map]
    apply congrArg (fun f => xs.flatMap f); funext e; simp [WeightReader.singles,Field.pair,fracField,intField,code,labelBytes]
  have len (xs : List Entry) : (asField xs).length=xs.length := List.length_map ..
  have h : shape z.val := z.property
  change unarySize _++(WeightReader.singles.list.write _++(WeightReader.pairs.list.write _++_))=_
  simp only [denseOutput,Field.list,trans,long,mat,len,List.length_mapIdx,List.length_append,List.flatMap_append,
    sing,←pair_record_bytes,b4,b3,b2,b1,base,begin,progress,Section.bytes,Function.update_self,
    Function.update_of_ne (by decide : Aux.leftOut≠.total),List.reverse_append,List.reverse_reverse,
    h.1,h.2.1,h.2.2,Section.pair,List.append_assoc,limits]
  rfl

theorem dense_ising_machine : ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ z : Input,f (input z)=weightedField.write (denseOutput z.val) := by
  let N := fun z : Input => (input z).length
  let start := fun z : Input => Function.update (fun _ => []) (.text:R) (input z)
  let T := fun z : Input => clean (base z.val) (secT z.val) []
  let L := fun z : Input => clean (b1 z.val) (secL z.val) []
  let L' := fun z : Input => clean (b2 z.val) (secL z.val) []
  let M := fun z : Input => clean (b3 z.val) (secM z.val) []
  let D := fun z : Input => clean (b4 z.val) (limits z.val) []
  have setup := stage_instructions N start T header header_eval
  have trans : PolyStage N T L := fraction_section N (fun z => base z.val) (fun z => z.val.1) .transverse (fun z => z.val.2.1)
    (fun z => secL z.val) (fun _ => canonical_nat_value _) (fun _ => rfl) (fun z => z.property.1 ▸ (dense_counts z).1)
  have head := stage_instructions N L L' pairsHeader (fun z => bond_header z.val)
  have long : PolyStage N L' M := fraction_section N (fun z => b2 z.val) (fun z => z.val.1) .longitudinal (fun z => z.val.2.2.1)
    (fun z => secM z.val) (fun _ => canonical_nat_value _) (fun _ => rfl) (fun z => z.property.2.1 ▸ (dense_counts z).1)
  have matrix : PolyStage N M D := fraction_section N (fun z => b3 z.val) (fun z => z.val.1) .matrix (fun z => z.val.2.2.2.1)
    (fun z => limits z.val) (fun _ => canonical_nat_value _) (fun _ => rfl) (fun z => (dense_counts z).2)
  have pack := stage_instructions N D (fun z => finished z.val) finish (fun z => finish_eval z.val)
  let last := fun z : Input => repeatedStore (finished z.val) .count (.aux .label) .text (value (finished z.val .count))
  have num (z : Input) : value (finished z.val .count)=(denseOutput z.val).1 := by
    change value (nodes.digits _)=_; rw [digits_eval]
    change value (wordNat z.val.1)+(WordExpr.numeral (I:=R) 1).eval _+value (timField.write z.val).length.bits=_
    rw [canonical_nat_value,numeral_eval,HeaderStage.value_of_binary_size]; rfl
  have unary : PolyStage N (fun z => finished z.val) last := by
    obtain ⟨a,P,run⟩ := repeated_word_program (.count:R) (.aux .label) (.aux .tmp) .text (by decide)
    refine ⟨a,P.comp (2*X+1),?_⟩; intro z B nb w
    have n := (dense_counts z).1
    have cap : value (finished z.val .count)≤2*B+1 := by rw [num]; change z.val.1+1+N z≤_; change z.val.1≤N z at n; omega
    simpa only [eval_comp,eval_mul,eval_ofNat,eval_add,eval_one,eval_X,last] using run (finished z.val) (2*B+1)
      (fun i => (w i).trans (by omega)) cap rfl
  have all := stage_then (stage_then (stage_then (stage_then (stage_then (stage_then setup trans) head) long) matrix) pack) unary
  apply stage_from_input input (fun z => weightedField.write (denseOutput z.val)) (.text:R) .text last all
  intro z; rw [dense_packet_encoding z]
  have ones (n : ℕ) : copiesOf [true] n=List.replicate n true := by induction n with
    | zero => rfl
    | succ k ih => simpa [copiesOf,List.replicate_succ] using ih
  change (copiesOf [true] (value (finished z.val .count))).reverse++(false::_)=_
  rw [num,ones]; simp [unarySize,List.append_assoc]
end HYM072.DenseRows
