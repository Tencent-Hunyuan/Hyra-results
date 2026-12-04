import Formal.GraphPrecheck
import Formal.Proof.EdgeHistory
import Formal.Proof.OccurrenceDecision
import Formal.Proof.ParserTag
import Formal.Proof.GuardedMachine
import Formal.Proof.SequenceMachine
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open Polynomial Encoding Turing

private theorem basic_prefix (Q : Polynomial ℚ) (w : Bits) :
    (graphPipeline Q (initial w)).isSome=(graphBasics Q w).isSome := by
  let ok := fun (n : ℕ) (e : EdgeLabel) => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)
  have pairEq (n : ℕ) (t : Bits) : LabelList.residual true n t=validTail edgeField (ok n) t := by
    exact pairTail n t
  let accept := fun (a b : Fraction) => decide (1≤Q.eval (w.length:ℚ)*(b.value-a.value))
  have eq : (graphPipeline Q (initial w)).isSome=(do
      let (n,t) ← readUnary w
      let u ← validTail edgeField (ok n) t
      let (a,r) ← readFraction u
      let (b,s) ← readFraction r
      if s.isEmpty && accept a b then some (setText (setText (HeaderStage.result w n t) u) []) else none : Option Cursor).isSome := by
    simp [graphPipeline,HeaderStage.header,listStep,ThresholdReader.passes,HeaderStage.result,initial,setText,
      HeaderStage.value_of_binary_size,pairEq,Function.comp_def,Option.bind_map,Option.bind_assoc,accept]
  rw [eq]
  have wire : graphField.decode w=(do
      let (n,t) ← readUnary w
      let (xs,u) ← edgeField.list.read t
      let (a,r) ← readFraction u
      let (b,s) ← readFraction r
      if s.isEmpty then some (n,xs,a,b) else none) := by
    simp [graphField,Encoding.Field.decode,Encoding.Field.pair,unaryField,fracField,Function.comp_def,Option.bind_assoc]
  unfold graphBasics; rw [wire]
  cases r₁ : readUnary w with
  | none => rfl
  | some q =>
    obtain ⟨n,t⟩ := q
    cases r₂ : edgeField.list.read t with
    | none => simp [validTail,r₂]
    | some q =>
      obtain ⟨xs,u⟩ := q
      cases r₃ : readFraction u with
      | none => cases h : xs.all (ok n) <;> simp [validTail,r₂,h,r₃]
      | some q =>
        rcases q with ⟨a,r⟩
        cases r₄ : readFraction r with
        | none => cases h : xs.all (ok n) <;> simp [validTail,r₂,h,r₃,r₄]
        | some q =>
          rcases q with ⟨b,s⟩
          cases h : xs.all (ok n) <;> cases tail : s.isEmpty <;> cases gap : accept a b <;>
            simp only [validTail,r₂,bind,pure,Option.bind_some,Option.bind_none,h,r₃,r₄,tail,gap,Bool.false_eq_true,ite_true,ite_false,Bool.true_and,Bool.false_and]
          all_goals change _=(_ : Option GraphWire).isSome <;> simp_all [ok,accept] <;> grind

private theorem basic_bounds (Q : Polynomial ℚ) (w : Bits) (z : GraphWire) (h : graphBasics Q w=some z) :
    graphField.decode w=some z ∧ ∀ e∈z.2.1,e.1<z.1 ∧ e.2<z.1 := by
  unfold graphBasics at h; cases hz : graphField.decode w with
  | none => simp [hz] at h
  | some t =>
    simp only [hz,bind,Option.bind_some] at h; split at h
    · rename_i test; obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
      exact ⟨rfl,fun e he => ⟨(test.1 e he).1,(test.1 e he).2.1⟩⟩
    · contradiction

theorem graph_precheck_machine (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) :
    Nonempty (TM2ComputableInPolyTime id id (fun w => [graphAdmitted Q w])) := by
  obtain ⟨a⟩ := HeaderStage.raw_header_stage
  obtain ⟨b⟩ := occurrence_list_stage true
  obtain ⟨c⟩ := ThresholdReader.threshold_pair_stage Q coeff
  obtain ⟨ab⟩ := stage_composition _ _ a b
  obtain ⟨abc⟩ := stage_composition _ _ ab c
  obtain ⟨tag⟩ := tagged_stage_machine (graphPipeline Q) abc
  obtain ⟨dup,⟨M⟩,spec⟩ := EdgeHistory.duplicate_test_machine
  obtain ⟨guard⟩ := GuardedMachine.guarded_bit_machine dup M [false]
  obtain ⟨whole⟩ := SequenceMachine.polynomial_time_composition id id id false _ _ tag guard
  have same : (GuardedMachine.choose dup [false] ∘ (fun w => (graphPipeline Q (initial w)).isSome::w))=
      (fun w => [graphAdmitted Q w]) := by
    funext w
    simp only [Function.comp_apply,GuardedMachine.choose,List.head?_cons,Option.getD_some,List.tail_cons,basic_prefix]
    cases h : graphBasics Q w with
    | none => simp [graphAdmitted,h]
    | some z =>
      obtain ⟨read,range⟩ := basic_bounds Q w z h
      obtain ⟨n,es,a,b⟩ := z
      have eq := decode_exact graph_exact_decoder _ _ read
      have bytes : w=unarySize n++edgeField.list.write es++(a.bits++b.bits) := by
        simpa [graphField,Encoding.Field.pair,unaryField,fracField,List.append_assoc] using eq
      simp only [Option.isSome_some,ite_true,graphAdmitted,h,Option.any_some]
      simpa only [←bytes] using spec n es (a.bits++b.bits) range
  exact ⟨same ▸ whole⟩

end ParserStage
end HYM072
