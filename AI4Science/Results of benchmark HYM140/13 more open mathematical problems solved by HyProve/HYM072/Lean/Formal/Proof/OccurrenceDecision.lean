import Formal.OccurrenceDecision
import Formal.Proof.HeaderStage
import Formal.Proof.OccurrenceLists
import Formal.Proof.ThresholdReader
import Formal.Proof.ParserDecision
import Formal.Proof.LabelList
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open Encoding Polynomial BitArithmetic Turing

private theorem validTail_spec (f : Encoding.Field A) (ok : A → Bool) (w t : Bits) :
    validTail f ok w=some t ↔ ∃ xs,f.list.read w=some (xs,t) ∧ xs.all ok=true := by
  cases h : f.list.read w with
  | none => simp [validTail,h]
  | some q =>
    obtain ⟨l,r⟩ := q
    cases b : l.all ok <;> simp [validTail,h,b,and_comm]

private theorem singleTail (n : ℕ) (w : Bits) : LabelList.residual false n w=validTail intField (fun i => decide (i<n)) w := by
  apply Option.ext; intro t
  rw [LabelList.linear_label_list_matches_wire,validTail_spec]
theorem pairTail (n : ℕ) (w : Bits) :
    LabelList.residual true n w=validTail edgeField (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)) w := by
  apply Option.ext; intro t
  rw [LabelList.pair_label_list_matches_wire,validTail_spec]

theorem precheck_equal (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) (w : Bits) :
    (occurrencePipeline Q (initial w)).isSome=(checkedOccurrence (fun n => Q.eval (n:ℚ)) w).isSome := by
  let P := Q.eval (w.length:ℚ)
  have positive (a b : Fraction) (pass : 1≤P*(b.value-a.value)) : a.value<b.value := by
    have nn : 0≤P := by dsimp only [P]; rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (coeff _) (by positivity)
    by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr h); linarith
  have lhs : (occurrencePipeline Q (initial w)).isSome=(do
      let (n,t) ← readUnary w
      let u ← validTail intField (fun i => decide (i<n)) t
      let v ← validTail edgeField (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)) u
      let (a,r) ← readFraction v
      let (b,s) ← readFraction r
      if s.isEmpty && decide (1≤P*(b.value-a.value)) then some (setText (setText (setText (HeaderStage.result w n t) u) v) []) else none : Option Cursor).isSome := by
    simp [occurrencePipeline,HeaderStage.header,listStep,ThresholdReader.passes,HeaderStage.result,
      initial,setText,Function.comp_def,Option.bind_map,Option.bind_assoc,HeaderStage.value_of_binary_size,singleTail,pairTail,P]
  rw [lhs]
  have wire : occField.decode w=(do
      let (n,t) ← readUnary w
      let (xs,u) ← intField.list.read t
      let (ys,v) ← edgeField.list.read u
      let (a,r) ← readFraction v
      let (b,s) ← readFraction r
      if s.isEmpty then some (n,xs,ys,a,b) else none) := by
    simp [occField,instanceField,Encoding.Field.decode,Encoding.Field.pair,Option.bind_assoc,
      unaryField,fracField,Function.comp_def]
  unfold checkedOccurrence; rw [wire]
  cases h : readUnary w with
  | none => rfl
  | some pr =>
    obtain ⟨n,t⟩ := pr
    cases e : intField.list.read t with
    | none => simp only [validTail,e,Option.bind_some,Option.bind_none,bind,Option.isSome_none]
    | some pr =>
      obtain ⟨xs,u⟩ := pr
      let A := xs.all (fun i => decide (i<n))
      cases h' : edgeField.list.read u with
      | none =>
        cases ha : A <;> simp only [A] at ha <;>
          simp only [validTail,e,h',Option.bind_some,Option.bind_none,bind,pure,ha,ite_true,ite_false,Bool.false_eq_true,Option.isSome_none]
      | some pr =>
        obtain ⟨ys,v⟩ := pr
        let B := ys.all (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2))
        cases a' : readFraction v with
        | none =>
          cases ha : A <;> cases hb : B <;> simp only [A,B] at ha hb <;>
            simp only [validTail,e,h',a',Option.bind_some,Option.bind_none,bind,pure,ha,hb,ite_true,ite_false,Bool.false_eq_true,Option.isSome_none]
        | some pr =>
          obtain ⟨a,r⟩ := pr
          cases b' : readFraction r with
          | none =>
            cases ha : A <;> cases hb : B <;> simp only [A,B] at ha hb <;>
              simp only [validTail,e,h',a',b',Option.bind_some,Option.bind_none,bind,pure,ha,hb,ite_true,ite_false,Bool.false_eq_true,Option.isSome_none]
          | some pr =>
            obtain ⟨b,s⟩ := pr
            have mulEq : (b.value-a.value)*Q.eval (w.length:ℚ)=P*(b.value-a.value) := mul_comm ..
            by_cases hp : 1≤P*(b.value-a.value)
            · have ab := positive a b hp
              cases ha : A <;> cases hb : B <;> cases ht : s.isEmpty <;> simp only [A,B] at ha hb <;>
                simp only [validTail,e,h',a',b',Option.bind_some,Option.bind_none,bind,pure,ha,hb,ht,occurrenceCheck,mulEq,
                  decide_eq_true hp,decide_eq_true ab,Bool.and_true,Bool.false_and,Bool.true_and,Bool.and_false,ite_true,ite_false,Bool.false_eq_true,
                  Option.isSome_some,Option.isSome_none]
            · cases ha : A <;> cases hb : B <;> cases ht : s.isEmpty <;> simp only [A,B] at ha hb <;>
                simp only [validTail,e,h',a',b',Option.bind_some,Option.bind_none,bind,pure,ha,hb,ht,occurrenceCheck,mulEq,
                  decide_eq_false hp,Bool.and_true,Bool.false_and,Bool.true_and,Bool.and_false,ite_true,ite_false,Bool.false_eq_true,
                  Option.isSome_some,Option.isSome_none]

theorem occurrence_precheck_stage (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) :
    Nonempty (Stage (occurrencePipeline Q)) := by
  obtain ⟨a⟩ := HeaderStage.raw_header_stage
  obtain ⟨b⟩ := occurrence_list_stage false
  obtain ⟨c⟩ := occurrence_list_stage true
  obtain ⟨d⟩ := ThresholdReader.threshold_pair_stage Q coeff
  obtain ⟨ab⟩ := stage_composition _ _ a b
  obtain ⟨abc⟩ := stage_composition _ _ ab c
  exact stage_composition _ _ abc d

theorem occurrence_precheck_machine (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => [(checkedOccurrence (fun n => Q.eval (n:ℚ)) w).isSome])) := by
  obtain ⟨all⟩ := occurrence_precheck_stage Q coeff
  have run := stage_predicate_machine (occurrencePipeline Q) all
  simpa only [precheck_equal Q coeff] using run

end ParserStage
end HYM072
