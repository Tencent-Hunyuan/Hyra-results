import Formal.SignedPacket
import Formal.Proof.SignedLists
import Formal.Proof.RegisterStages
import Formal.Proof.RepeatWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem signed_packet_bytes (z : WeightedWire) : weightedField.write (signedOutput z)=unarySize (signedOutput z).1++wireBody z := by
  have sing (xs : List Entry) : (singlesOf xs).flatMap WeightReader.singles.write=xs.flatMap (code false) := by
    simp only [singlesOf,List.flatMap_map]
    apply congrArg (fun f => xs.flatMap f); funext e; simp [WeightReader.singles,Field.pair,fracField,intField,code,labelBytes]
  have num (k : Kind) : (rowList k z).length=(if k.inputPair then z.2.2.1.length else z.2.1.length) := by
    cases k <;> simp [rowList,Kind.inputPair,fieldsIn,liftedSingles]
  have len (xs : List Entry) : (singlesOf xs).length=xs.length := List.length_map ..
  have triple (k : ℕ) : k+(k+k)=3*k := by omega
  change unarySize _++(WeightReader.singles.list.write _++(WeightReader.pairs.list.write _++_))=_
  simp only [signedOutput,Field.list,List.flatMap_append,List.length_append,wireBody,headerLimits,sing,len,
    num,Kind.inputPair,Kind.outputPair,ite_true,Bool.false_eq_true,ite_false,List.append_assoc,←pair_record_bytes,triple]
  rfl

private theorem node_count (z : WeightedWire) : value (ready z .count)=(signedOutput z).1 := by
  change value (signedNodeWord.digits _)=_; rw [digits_eval]
  change value (wordNat z.1)+value (wordNat z.2.2.1.length)+value (inputSize z).bits=_
  rw [canonical_nat_value,canonical_nat_value,HeaderStage.value_of_binary_size]; rfl

private theorem packet_expr (s : Store R) :
    ∃ t,straightEval collectRows s=some t ∧ t .count=signedNodeWord.digits s ∧
    t (.aux .threshold)=false::(uint (value (s (.aux .singles))+value (s (.aux .pairs)))++
      (s (.aux .leftOut)).reverse++uint (3*value (s (.aux .pairs)))++(s (.aux .rightOut)).reverse++
      (s (.aux .label)).reverse++(s (.aux .out)).reverse++s (.aux .threshold)) ∧
    (∀ i,i≠.count → i≠.aux .threshold → t i=
      (if i=.aux .label then [true] else if i=.aux .tmp ∨ i=.aux .out ∨ i=.aux .leftOut ∨ i=.aux .rightOut then [] else s i)) := by
  simp only [collectRows,countPrefix,List.cons_append,List.nil_append,straightEval,List.foldlM_cons,List.foldlM_nil,
    Instruction.eval,FieldLayout.write,bind,Option.bind_some,pure,exists_eq_left',Option.some.injEq]
  refine ⟨rfl,?_,?_⟩
  · simp [WordExpr.digits,WordExpr.eval,Operation.apply,numeral_eval,Function.update,prefixed,List.append_assoc]
  · intro i h a; cases i with
    | aux k => cases k <;> simp_all [Function.update,prefixed,WordExpr.digits]
    | _ => simp_all [Function.update,prefixed,WordExpr.digits]

theorem signed_collect (z : WeightedWire) :
    straightEval collectRows (clean (lastBase z) (thresholds z) [])=some (ready z) := by
  let s := clean (lastBase z) (thresholds z) []
  obtain ⟨t,run,c,out,other⟩ := packet_expr s
  refine run.trans (congrArg some ?_); funext i
  have rest (k : Aux) (ne : k≠.threshold) := other (.aux k) (by decide +revert) (by simpa using ne)
  cases i with
  | count => exact c
  | aux k =>
    cases k <;> first | exact rest _ (by decide) | skip
    change t (.aux .threshold)=false::wireBody z
    have singles : value (s (.aux .singles))=z.2.1.length := by
      change value (wordNat (fieldsIn z).length)=_; rw [canonical_nat_value]; simp [fieldsIn,liftedSingles]
    have pairs : value (s (.aux .pairs))=z.2.2.1.length := canonical_nat_value _
    rw [out,singles,pairs]
    simp [s,lastBase,midBase,progress,Kind.bytes,emitBase,wireBody,rowList,Kind.inputPair,Kind.outputPair,clean,List.append_assoc]
  | _ => exact other _ (by decide) (by decide)

private theorem empty_progress (p : Bool) (b : Base) (n d : ℕ) (c : b .total=wordNat 0) : progress p b n d []=b := by
  funext i; cases p <;> cases i <;> simp [progress,Kind.bytes,c]

theorem signed_raw_machine : ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ z : WeightedWire,f (weightedField.write z)=weightedField.write (signedOutput z) := by
  let initial := fun z : WeightedWire => Function.update (fun _ => []) (.text:R) (weightedField.write z)
  let start := fun z : WeightedWire => clean (massBase z) (thresholds z) []
  let scale := fun z : WeightedWire => clean (scaledBase z) (thresholds z) []
  let sing := fun z : WeightedWire => clean (emitBase z) ((fieldsIn z).flatMap (code false)++rightSection z) (wordNat (fieldsIn z).length)
  let mid := fun z : WeightedWire => clean (midBase z) (rightSection z) []
  let pairs := fun z : WeightedWire => clean (midBase z) (z.2.2.1.flatMap (code true)++thresholds z) (wordNat z.2.2.1.length)
  let last := fun z : WeightedWire => clean (lastBase z) (thresholds z) []
  have h : PolyStage inputSize initial start := by
    obtain ⟨a,P,run⟩ := mass_program; refine ⟨a,P,?_⟩; intro z B nb _
    obtain ⟨j,le,ev⟩ := run z; exact ⟨j,le.trans (nat_poly_mono P nb),ev⟩
  have r := stage_instructions inputSize start scale setScale read_signed_scale
  have l := stage_instructions inputSize scale sing beginEmit start_signed_output
  have counts (z : WeightedWire) := weighted_raw_counts _ z (decode_written weighted_codec _)
  have a : PolyStage inputSize sing mid := by
    obtain ⟨a,P,run⟩ := signed_list_writer false
    refine ⟨a,P,?_⟩; intro z B nb w
    obtain ⟨nodes,num⟩ := counts z
    change z.1≤ inputSize z at nodes; change z.2.1.length+z.2.2.1.length≤ inputSize z at num
    have c : (fieldsIn z).length≤B := by simp [fieldsIn,liftedSingles]; omega
    have e := run (emitBase z) z.1 (scaleAt z) B (fieldsIn z) (rightSection z) _ (nodes.trans nb) (canonical_nat_value _)
      (w .count) c (w .text) (fun i => w (.aux i)) (canonical_nat_value _) rfl rfl
    rwa [empty_progress false _ _ _ rfl] at e
  have next : PolyStage inputSize mid pairs := stage_instructions _ _ _ beforeBonds (fun z => by
    simpa only [mid,pairs,split_bonds] using raw_count (midBase z) z.2.2.1.length _)
  have b : PolyStage inputSize pairs last := by
    obtain ⟨a,P,run⟩ := signed_list_writer true
    refine ⟨a,P,?_⟩; intro z B nb w
    obtain ⟨nodes,num⟩ := counts z
    change z.1≤ inputSize z at nodes; change z.2.1.length+z.2.2.1.length≤ inputSize z at num
    have e := run (midBase z) z.1 (scaleAt z) B z.2.2.1 (thresholds z) _ (nodes.trans nb) (canonical_nat_value _)
      (w .count) (by omega) (w .text) (fun i => w (.aux i)) (canonical_nat_value _) rfl rfl
    rwa [empty_progress true _ _ _ rfl] at e
  have collect := stage_instructions inputSize last ready collectRows signed_collect
  let result := fun z => repeatedStore (ready z) .count (.aux .label) (.aux .threshold) (value (ready z .count))
  have unary : PolyStage inputSize ready result := by
    obtain ⟨a,P,run⟩ := repeated_word_program (.count:R) (.aux .label) (.aux .tmp) (.aux .threshold) (by decide)
    refine ⟨a,P.comp (3*X),?_⟩; intro z B nb w
    have ⟨nodes,num⟩ := counts z
    change z.1≤ inputSize z at nodes; change z.2.1.length+z.2.2.1.length≤ inputSize z at num
    have cap : value (ready z .count)≤3*B := by rw [node_count]; change z.1+z.2.2.1.length+inputSize z≤_; omega
    simpa only [eval_comp,eval_mul,eval_ofNat,eval_X,result] using run (ready z) (3*B) (fun i => (w i).trans (by omega)) cap rfl
  have combined := (stage_then (stage_then (stage_then (stage_then (stage_then (stage_then (stage_then h r) l) a) next) b) collect) unary)
  change PolyStage (fun z => (weightedField.write z).length) (fun z => Function.update (fun _ => []) (.text:R) (weightedField.write z)) result at combined
  apply stage_from_input weightedField.write (fun z => weightedField.write (signedOutput z)) (.text:R) (.aux .threshold) result combined
  intro z
  have ones (n : ℕ) : copiesOf [true] n=List.replicate n true := by induction n with
    | zero => rfl
    | succ k ih => simpa [copiesOf,List.replicate_succ] using ih
  rw [signed_packet_bytes]; change (copiesOf [true] (value (ready z .count))).reverse++(false::wireBody z)=_
  rw [node_count,ones]; simp [unarySize,List.append_assoc]

end HYM072.SignedTotals
