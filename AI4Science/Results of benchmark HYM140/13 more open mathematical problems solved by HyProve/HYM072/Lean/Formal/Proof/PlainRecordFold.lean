import Formal.PlainRecordFold
import Formal.Proof.AssemblyInput
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding PortGridScan RegisterAction BitArithmetic Polynomial

theorem plain_section_bytes (z : OccWire) :
    afterQubits z=uint (oneLabels z.2.1).length++((oneLabels z.2.1).flatMap (entryBytes false)++rightList z) ∧
    rightList z=uint z.2.2.1.length++(z.2.2.1.flatMap (entryBytes true)++thresholds z) := by
  constructor
  · simp [afterQubits,leftPayload,oneLabels,List.flatMap_map,Function.comp_def,entryBytes,intField]
  · rfl

theorem parse_label_eval (p : Bool) (b : Bank) (q : EdgeLabel) (t : Bits) :
    straightEval (parseLabel p) (start (cursor b (entryBytes p q++t)))=some (start (withLabel p (cursor b t) q)) := by
  cases p <;> simp only [straightEval,parseLabel,entryBytes,List.append_assoc,List.singleton_append,List.nil_append,
    Bool.false_eq_true,ite_false,ite_true,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,
    cursor,start,state,src,atKey,Function.update_self,Function.update_of_ne (by decide : (.slot (key .text):R)≠work .u),
    read_uint_code,Option.map_some,bind,Option.bind_some,pure]
  all_goals congr 1; funext i; cases i <;> first | rfl | (rename_i x; cases x <;> first | rfl | (rename_i a; cases a <;> first | rfl | (rename_i j; cases j <;> rfl)))

private theorem clear_label_eval (p : Bool) (b : Bank) (q : EdgeLabel) (t : Bits)
    (u : b (workKey .u)=[]) (v : b (workKey .v)=[]) :
    straightEval clearLabels (start (withLabel p (cursor b t) q))=some (start (cursor b t)) := by
  simp only [straightEval,clearLabels,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext i; cases i with
  | slot x =>
    by_cases hu : x=workKey .u <;> by_cases hv : x=workKey .v <;> cases p <;>
      simp_all [start,state,withLabel,cursor,Function.update,work,workKey,key,atKey]
  | _ => rfl

theorem plain_label_fold (p : Bool) (body : Action R) (C : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,
    ∀ (xs : List EdgeLabel) (rest cnt : Bits) (b : ℕ → Bank) (B : ℕ),
    value cnt=xs.length → cnt.length≤B → xs.length≤B →
    (∀ j,j≤xs.length → ∀ i,(start (cursor (b j) (remainder p xs rest j)) i).length≤B) →
    (∀ j (h : j<xs.length),Runs body (start (withLabel p (cursor (b j) (remainder p xs rest (j+1))) xs[j]))
      (start (withLabel p (cursor (b (j+1)) (remainder p xs rest (j+1))) xs[j])) (C.eval B)) →
    (∀ j,j≤xs.length → b j (workKey .u)=[] ∧ b j (workKey .v)=[]) →
    Runs a (state (cursor (b 0) (xs.flatMap (entryBytes p)++rest)) cnt 0 0)
      (start (cursor (b xs.length) rest)) (P.eval B) := by
  obtain ⟨read,F,parse⟩ := straight_program (parseLabel p)
  obtain ⟨last,H,clear⟩ := straight_program clearLabels
  let W := Polynomial.X+F+C
  let J := F+C+H.comp W
  refine ⟨((read.seq body).seq last).counted .clock,8*Polynomial.X+4+(Polynomial.X+1)*(J+16*Polynomial.X+20),?_⟩
  intro xs rest cnt b B num len bound width each empty
  let data j := start (cursor (b j) (remainder p xs rest j))
  let init := state (cursor (b 0) (xs.flatMap (entryBytes p)++rest)) cnt 0 0
  have initEq : Function.update init .clock []=data 0 := by funext i; cases i <;> simp [init,data,start,state,remainder]
  have one (j : ℕ) (lt : j<value (init .clock)) : Runs ((read.seq body).seq last) (data j) (data (j+1)) (J.eval B) := by
    have h : j<xs.length := by change j<value cnt at lt; omega
    have split : remainder p xs rest j=entryBytes p xs[j]++remainder p xs rest (j+1) := by
      unfold remainder; rw [List.drop_eq_getElem_cons h,List.flatMap_cons,List.append_assoc]
    have front := parse _ _ B (split ▸ width j h.le) (parse_label_eval p (b j) xs[j] _)
    rw [←split] at front
    have mid := each j h
    have together := run_sequence _ _ _ _ _ _ _ front mid
    have sz (i : R) : (start (withLabel p (cursor (b (j+1)) (remainder p xs rest (j+1))) xs[j]) i).length≤W.eval B := by
      have x := WeightedRecords.stack_width_after together (width j h.le) i
      simp only [W,eval_add,eval_X]; omega
    have fin := clear _ _ _ sz (clear_label_eval p (b (j+1)) xs[j] _ (empty _ h).1 (empty _ h).2)
    simpa only [J,eval_add,eval_comp,data] using run_sequence _ _ _ _ _ _ _ together fin
  obtain ⟨j,hj,run⟩ := run_counted .clock ((read.seq body).seq last) init data _ initEq one
  change j≤8*cnt.length+4+(value cnt+1)*(J.eval B+16*cnt.length+20) at hj
  have max := Nat.mul_le_mul (Nat.add_le_add_right (num ▸ bound : value cnt≤B) 1) (by omega : J.eval B+16*cnt.length+20≤J.eval B+16*B+20)
  refine ⟨j,by simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; omega,?_⟩
  change StackProgram.Executes _ _ j ⟨ready,fresh (data (value cnt))⟩ at run
  simpa only [num,data,remainder,List.drop_length,List.flatMap_nil,List.nil_append,init] using run

end HYM072.AssemblyInput
