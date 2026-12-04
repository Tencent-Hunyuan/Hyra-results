import Formal.AssemblyInput
import Formal.Proof.ChainPrecisionWords
import Formal.Proof.CanonicalRegister
import Formal.Proof.RawOccurrenceGraph
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open RegisterAction BitArithmetic Encoding PortGridScan Polynomial

theorem wire_data (z : OccWire) : occField.write z=unarySize z.1++afterQubits z := by
  simp [occField,instanceField,Field.list,Field.pair,unaryField,fracField,afterQubits,leftPayload,rightList,rightPayload,thresholds,List.append_assoc]

private theorem header_eval (z : OccWire) : straightEval headerOps (Function.update (fun _ => []) src (occField.write z))=some (start (measured z)) := by
  let init := Function.update (fun _ => []) src (occField.write z)
  let b := Function.update (Function.update empty (key .size) (N z).bits) (key .text) (afterQubits z)
  let mid := Function.update (Function.update (state b [] 0 0) .index []) .found (afterQubits z).length.bits
  let ops : List (Instruction R) := [.assign .tmp (.input src),.length .tmp (atKey .size) (by decide),.skipUnary src,
    .assign .tmp (.input src),.length .tmp .found (by decide)]
  have front : straightEval ops init=some mid := by
    simp only [straightEval,ops,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,WordExpr.digits,bind,Option.bind_some,pure,
      init,Function.update_self,Function.update_of_ne (by decide : src≠atKey .size),Function.update_of_ne (by decide : src≠(.tmp:R)),
      wire_data,read_unary_code,Option.map_some]
    congr 1; funext i; rcases i with _|_|_|_|x <;> first | rfl | (rcases x with _|_|_|_|_|_|_|_|_|_|_|a <;>
      first | rfl | (rcases a with k|k|k <;> first | rfl | (cases k <;> first | rfl | simp [mid,b,empty,state,Function.update,src,atKey,key,N,wire_data])))
  let e : WordExpr R := .bin .sub (.bin .sub (.input (atKey .size)) (.input .found)) (.numeral 1)
  have raw : N z=z.1+1+(afterQubits z).length := by simp [N,wire_data,unarySize]; omega
  have count : e.eval (fun i => value (mid i))=z.1 := by
    change value (N z).bits-value (afterQubits z).length.bits-(WordExpr.numeral 1).eval _=_
    rw [HeaderStage.value_of_binary_size,HeaderStage.value_of_binary_size,numeral_eval,raw]; omega
  unfold headerOps straightEval; rw [List.foldlM_append,List.foldlM_append]
  change (((straightEval ops init).bind _).bind _)=_
  rw [front]; simp only [Option.bind_some]
  rw [show List.foldlM Instruction.eval mid _=_ from store_uint_evaluation .tmp (atKey .nodes) _ e mid,count]
  simp only [List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | (rename_i k; cases k <;> first | rfl | (rename_i a; cases a <;> first | rfl | (rename_i k; cases k <;> rfl)))

theorem save_list_eval (p : Bool) (b : Bank) (m : ℕ) (t : Bits) :
    straightEval (saveOps p) (start (Function.update b (key .text) (uint m++t)))=some (state (savedList b p m t) (wordNat m) 0 0) := by
  cases p <;> simp only [straightEval,saveOps,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,replacePair,
    start,state,src,atKey,Function.update_self,read_uint_code,bind,Option.map_some,Option.bind_some,pure]
  all_goals congr 1; funext i; cases i <;> first | rfl | (rename_i k; cases k <;> first | rfl | (rename_i a; cases a <;> first | rfl | (rename_i k; cases k <;> rfl)))

theorem fraction_fields_eval (b : Bank) (lo hi : Fraction) :
    straightEval readFractions (start (Function.update b (key .text) (lo.bits++hi.bits)))=some (start (afterFractions b lo hi)) := by
  simp only [straightEval,readFractions,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,start,state,src,atKey,Fraction.bits,
    List.cons_append,List.nil_append,List.append_assoc,List.head?_cons,List.tail_cons,Function.update_self,
    Function.update_of_ne (by decide : key Basic.text≠key .lowSign),Function.update_of_ne (by decide : (Reg.slot (key .text):R)≠.slot (key .lowSign)),
    Function.update_of_ne (by decide : (Reg.slot (key .text):R)≠.slot (key .lowNum)),Function.update_of_ne (by decide : (Reg.slot (key .text):R)≠.slot (key .lowDen)),
    Function.update_of_ne (by decide : (Reg.slot (key .text):R)≠.slot (key .highSign)),Function.update_of_ne (by decide : (Reg.slot (key .text):R)≠.slot (key .highNum)),
    read_uint_code,show readUInt (uint hi.denominator)=some (hi.denominator,[]) by simpa using read_uint_code hi.denominator [],
    Option.map_some,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | (rename_i k; cases k <;> first | rfl | (rename_i a; cases a <;> first | rfl | (rename_i k; cases k <;> rfl)))

theorem measure_occurrence_header : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : OccWire,
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (measured z)) (P.eval (N z)) := by
  obtain ⟨a,P,run⟩ := straight_program headerOps
  exact ⟨a,P,fun z => run _ _ _ (fun i => by by_cases h : i=src <;> simp [Function.update,h,N]) (header_eval z)⟩

end HYM072.AssemblyInput
