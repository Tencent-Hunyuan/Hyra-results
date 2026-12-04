import Formal.PlainRecordFold
import Formal.Proof.PlainRecordFold
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding PortGridScan RegisterAction BitArithmetic Polynomial

private theorem consume_section (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (xs : List EdgeLabel) (rest : Bits) (B : ℕ),
    let raw := xs.flatMap (entryBytes p)++rest
    b (workKey .u)=[] → b (workKey .v)=[] → xs.length≤B →
    (∀ i,(start (cursor b (uint xs.length++raw)) i).length≤B) →
    Runs a (start (cursor b (uint xs.length++raw))) (start (cursor (savedList b p xs.length raw) rest)) (P.eval B) := by
  obtain ⟨head,F,save⟩ := straight_program (saveOps p)
  obtain ⟨parser,T,parse⟩ := straight_program (parseLabel p)
  obtain ⟨nop,G,skip⟩ := straight_program ([] : List (Instruction R))
  obtain ⟨all,H,fold⟩ := plain_label_fold p nop (G.comp (Polynomial.X+T))
  let W := Polynomial.X+F+1
  refine ⟨head.seq all,F+H.comp W,?_⟩
  intro b xs rest B; dsimp only; intro u v len sz
  let raw := xs.flatMap (entryBytes p)++rest
  let b' := savedList b p xs.length raw
  have h := save _ _ B sz (save_list_eval p b xs.length raw)
  have width (i : R) : (state b' (wordNat xs.length) 0 0 i).length≤W.eval B :=
    (WeightedRecords.stack_width_after h sz i).trans (by simp [W,eval_add])
  have text : b' (key .text)=raw := by cases p <;> rfl
  have vu : b' (workKey .u)=[] := by cases p <;> exact u
  have vv : b' (workKey .v)=[] := by cases p <;> exact v
  have sizeRaw : raw.length≤W.eval B := text ▸ width src
  have cursorWidth (j : ℕ) (i : R) : (start (cursor b' (remainder p xs rest j)) i).length≤W.eval B := by
    have l := congrArg (fun l : List EdgeLabel => (l.flatMap (entryBytes p)++rest).length) (List.take_append_drop j xs)
    simp only [List.flatMap_append,List.length_append] at l
    cases i with
    | slot k =>
      by_cases t : k=key .text
      · subst k; change (Function.update b' (key .text) _ (key .text)).length≤_
        rw [Function.update_self]; change (remainder p xs rest j).length≤_; simp only [remainder,List.length_append,raw] at sizeRaw ⊢; omega
      · simpa only [start,cursor,state,Function.update_of_ne t] using width (.slot k)
    | tmp | clock => simp [start,state]
    | index => exact width .index
    | found => exact width .found
  have nest := fold xs rest (wordNat xs.length) (fun _ => b') (W.eval B) (canonical_nat_value _) (width .clock)
    (len.trans (by simp [W,eval_add]; omega)) (fun j _ => cursorWidth j) (by
      intro j lt
      rw [eval_comp,eval_add,eval_X]
      apply skip _ _ _ _ rfl
      have split : remainder p xs rest j=entryBytes p xs[j]++remainder p xs rest (j+1) := by
        unfold remainder; rw [List.drop_eq_getElem_cons lt,List.flatMap_cons,List.append_assoc]
      have front := parse _ _ _ (split ▸ cursorWidth j) (parse_label_eval p b' xs[j] _)
      rw [←split] at front
      exact WeightedRecords.stack_width_after front (cursorWidth j)) (fun _ _ => ⟨vu,vv⟩)
  have same : cursor b' raw=b' := by rw [cursor,←text,Function.update_eq_self]
  rw [show xs.flatMap (entryBytes p)++rest=raw from rfl,same] at nest
  simpa only [eval_add,eval_comp,cursor,b',raw] using run_sequence _ _ _ _ _ _ _ h nest

theorem occurrence_input_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : OccWire,
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (collected z)) (P.eval (N z)) := by
  obtain ⟨head,A,get⟩ := measure_occurrence_header
  obtain ⟨left,F,one⟩ := consume_section false
  obtain ⟨right,G,two⟩ := consume_section true
  obtain ⟨last,H,read⟩ := straight_program readFractions
  let U := Polynomial.X+A
  let V := U+F.comp U
  let W := V+G.comp V
  refine ⟨((head.seq left).seq right).seq last,A+F.comp U+G.comp V+H.comp W,?_⟩
  intro z; let init := Function.update (fun _ => []) src (occField.write z)
  have width (i : R) : (init i).length≤N z := by by_cases h : i=src <;> simp [init,Function.update,h,N]
  have a := get z
  have wa (i : R) : (start (measured z) i).length≤U.eval (N z) := by simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after a width i
  have cap := (occurrence_wire_counts _ _ (decode_written occurrence_codec z)).2.2
  have n : z.2.1.length+z.2.2.1.length≤N z := cap
  let xs := oneLabels z.2.1
  have ln : xs.length=z.2.1.length := by simp [xs,oneLabels]
  have leftBytes : xs.flatMap (entryBytes false)++rightList z=leftPayload z := by simp [xs,oneLabels,leftPayload,List.flatMap_map,Function.comp_def,entryBytes,intField]
  have rightBytes : z.2.2.1.flatMap (entryBytes true)++thresholds z=rightPayload z := rfl
  have here : cursor (measured z) (uint xs.length++(xs.flatMap (entryBytes false)++rightList z))=measured z := by
    rw [←(plain_section_bytes z).1]; exact Function.update_eq_self ..
  have big : N z≤U.eval (N z) := by simp [U,eval_add]
  have b := one (measured z) xs (rightList z) (U.eval (N z)) rfl rfl (by omega) (by rw [here]; exact wa)
  rw [here,leftBytes,ln] at b
  let bs := savedList (measured z) false z.2.1.length (leftPayload z)
  have wb (i : R) : (start (cursor bs (rightList z)) i).length≤V.eval (N z) := by
    simpa only [bs,V,eval_add,eval_comp] using WeightedRecords.stack_width_after b wa i
  have big' : U.eval (N z)≤V.eval (N z) := by simp [V,eval_add]
  have c := two bs z.2.2.1 (thresholds z) (V.eval (N z)) rfl rfl (by omega) (by rw [←(plain_section_bytes z).2]; exact wb)
  rw [←(plain_section_bytes z).2,rightBytes] at c
  let cs := savedList bs true z.2.2.1.length (rightPayload z)
  have wc (i : R) : (start (cursor cs (thresholds z)) i).length≤W.eval (N z) := by
    simpa only [cs,W,eval_add,eval_comp] using WeightedRecords.stack_width_after c wb i
  have d := read _ _ _ wc (fraction_fields_eval cs _ _)
  simpa only [collected,bs,cs,eval_add,eval_comp,thresholds,cursor] using
    run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ a b) c) d
end HYM072.AssemblyInput
