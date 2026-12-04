import Formal.PinInputMachine
import Formal.Proof.PinSections
import Formal.Proof.WireLength
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightSummary WeightedRecords Polynomial

theorem split_fields (z : WeightedWire) :
    sectionBytes z=uint (fieldsIn z).length++((fieldsIn z).flatMap (code false)++rightSection z) := by
  rw [fieldsIn,single_record_bytes]
  simp [sectionBytes,Field.list,liftedSingles,List.append_assoc]
theorem split_bonds (z : WeightedWire) :
    rightSection z=uint z.2.2.1.length++(z.2.2.1.flatMap (code true)++thresholds z) := by
  simp [rightSection,Field.list,pair_record_bytes,List.append_assoc]

theorem stages {l r : List (Instruction R)} {x y z : Store R} (h : straightEval l x=some y)
    (k : straightEval r y=some z) : straightEval (l++r) x=some z := by
  unfold straightEval at *; rw [List.foldlM_append,h]; exact k

private theorem start_bytes (b : Base) (n k : ℕ) (rest : Bits)
    (src : b .source=uint k++rest) (len : value (b .size)=n+1+(b .source).length) (tmp : b .tmp=[]) :
    straightEval beforeFields (clean b [] [])=
      some (clean (Function.update (Function.update b .times (wordNat n)) .total (wordNat 0)) rest (wordNat k)) := by
  let s := clean b [] []
  let x := Function.update s (.text:R) (b .source)
  let y := Function.update (Function.update x (.aux .tmp) []) (.aux .times) (b .source).length.bits
  let expr : WordExpr R := .bin .sub (.bin .sub (.input (.aux .size)) (.input (.aux .times))) (.numeral 1)
  have nval : expr.eval (fun i => value (y i))=n := by
    change value (b .size)-value (b .source).length.bits-(WordExpr.numeral (I:=R) 1).eval _=_
    rw [len,HeaderStage.value_of_binary_size,numeral_eval]; omega
  have start : straightEval sectionLength s=some y := by
    simp only [sectionLength,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,
      replacePair,Function.update_self,Function.update_idem,bind,Option.bind_some,pure]
    rfl
  have num := store_uint_evaluation (.aux .tmp) (.aux .times) (by decide : (Reg.aux Aux.tmp:R)≠.aux .times) expr y
  rw [nval] at num
  unfold beforeFields
  apply stages (stages start num)
  simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,replacePair,
    bind,pure,Option.bind_some]
  have read : readUInt (b .source)=some (k,rest) := src ▸ read_uint_code k rest
  change ((Option.map _ (readUInt (b .source))).bind some)=_
  rw [read]; simp only [Option.map_some,Option.bind_some]
  congr 1; funext i
  cases i with
  | aux v => cases v <;> first | rfl | exact tmp.symm
  | _ => rfl

private theorem start_rows (z : WeightedWire) :
    straightEval beforeFields (summaryStore z 0)=some
      (clean (afterSingles (firstRows z) z.1 []) ((fieldsIn z).flatMap (code false)++rightSection z) (wordNat (fieldsIn z).length)) := by
  let b := summarized z 0
  have len : value (b .size)=z.1+1+(b .source).length := by
    rw [show value (b .size)=inputSize z from (summary_values z 0).1]
    change (unarySize z.1++sectionBytes z).length=z.1+1+(sectionBytes z).length
    simp [unarySize]; omega
  have h := start_bytes b z.1 (fieldsIn z).length _ (split_fields z) len rfl
  have eq : Function.update (Function.update b .times (wordNat z.1)) .total (wordNat 0)=afterSingles (firstRows z) z.1 [] := by
    funext i; cases i <;> rfl
  rw [eq] at h; exact h

theorem weighted_header_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text:R) (weightedField.write z))
      (clean (afterSingles (firstRows z) z.1 []) ((fieldsIn z).flatMap (code false)++rightSection z) (wordNat (fieldsIn z).length))
      (P.eval (inputSize z)) := by
  obtain ⟨scan,A,summary⟩ := weighted_summary_program 0 (by simp [nonnegativeCoeffs])
  obtain ⟨prep,C,setup⟩ := straight_program beforeFields
  refine ⟨scan.seq prep,A+C.comp (Polynomial.X+A),?_⟩
  intro z
  have wi (i : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) i).length≤ inputSize z := by
    cases i <;> simp [Function.update,inputSize]
  have r := summary z; simp only [eval_zero] at r
  have p := setup _ _ _ (stack_width_after r wi) (start_rows z)
  simpa only [eval_add,eval_comp,eval_X] using run_sequence _ _ _ _ _ _ _ r p

private theorem next_rows (z : WeightedWire) :
    straightEval beforeBonds (clean (middleRows z) (rightSection z) [])=
    some (clean (middleRows z) (z.2.2.1.flatMap (code true)++thresholds z) (wordNat z.2.2.1.length)) := by
  simp only [straightEval,beforeBonds,List.foldlM_cons,List.foldlM_nil,Instruction.eval,clean,split_bonds,
    read_uint_code,replacePair,Option.map_some,Option.bind_some,bind,pure]
  congr 1; funext i; cases i <;> rfl

theorem pin_input_program : ∃ a : Action R,∃ F : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text:R) (weightedField.write z))
      (clean (readRows z) (thresholds z) []) (F.eval (inputSize z)) := by
  obtain ⟨scan,A,summary⟩ := weighted_summary_program 0 (by simp [nonnegativeCoeffs])
  obtain ⟨prep,C,setup⟩ := straight_program beforeFields
  obtain ⟨one,F,fields⟩ := pin_field_list
  obtain ⟨next,G,advance⟩ := straight_program beforeBonds
  obtain ⟨two,H,bonds⟩ := pin_bond_list
  let U := Polynomial.X+A
  let V := U+C.comp U
  let W := V+F.comp V
  let Z := W+G.comp W
  refine ⟨(((scan.seq prep).seq one).seq next).seq two,A+C.comp U+F.comp V+G.comp W+H.comp Z,?_⟩
  intro z; let N := inputSize z; let xs := fieldsIn z; let b := firstRows z
  have wi (i : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) i).length≤N := by
    cases i <;> simp [Function.update,N,inputSize]
  have r := summary z
  simp only [eval_zero] at r
  have w (i : R) : (summaryStore z 0 i).length≤U.eval N := by simpa only [U,eval_add,eval_X] using stack_width_after r wi i
  have p := setup _ _ _ w (start_rows z)
  have ww (i : R) : (clean (afterSingles b z.1 []) (xs.flatMap (code false)++rightSection z) (wordNat xs.length) i).length≤V.eval N := by
    simpa only [V,eval_add,eval_comp] using stack_width_after p w i
  have ⟨nodes,terms⟩ := weighted_raw_counts _ z (decode_written weighted_codec _)
  change z.1≤N at nodes; change z.2.1.length+z.2.2.1.length≤N at terms
  have xn : xs.length=z.2.1.length := by simp [xs,fieldsIn,liftedSingles]
  have large : N≤V.eval N := by simp [V,U,eval_add]; omega
  have wb (i : Aux) : (b i).length≤V.eval N := by
    have q := ww (.aux i)
    cases i <;> first | exact q | exact Nat.zero_le _
  have f := fields z.1 _ b xs (rightSection z) (wordNat xs.length) (nodes.trans large) (canonical_nat_value _)
    (ww .count) (by omega) (ww .text) wb (canonical_nat_value _) rfl
  have fw (i : R) : (clean (middleRows z) (rightSection z) [] i).length≤W.eval N := by
    simpa only [W,eval_add,eval_comp,N,b,xs,middleRows] using stack_width_after f ww i
  have g := advance _ _ _ fw (next_rows z)
  let ps := z.2.2.1
  have gw (i : R) : (clean (middleRows z) (ps.flatMap (code true)++thresholds z) (wordNat ps.length) i).length≤Z.eval N := by
    simpa only [Z,eval_add,eval_comp] using stack_width_after g fw i
  have lz : V.eval N≤Z.eval N := by simp [Z,W,eval_add]; omega
  have h := bonds _ (middleRows z) ps (thresholds z) (wordNat ps.length) (canonical_nat_value _) (gw .count) (by dsimp [ps]; omega)
    (gw .text) (fun i => gw (.aux i)) rfl
  simpa only [eval_add,eval_comp,N,readRows] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _
    (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ r p) f) g) h
end HYM072.PinRows
