import Formal.WeightedSyntax
import Formal.Proof.WeightReader
import Formal.Proof.FamilyCertificate
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WeightReader
open Encoding ParserStage LabelReader BitArithmetic CountedReader Turing

private theorem tail_eq (p : Bool) (n : ℕ) (f : Encoding.Field T) (ok : T → Bool)
    (body : LabelReader.residual p n=itemTail f ok) : tailOf p n=itemTail (fracField.pair f) (fun q => ok q.2) := by
  funext w
  cases e : readFraction w with
  | none => simp [tailOf,fracField,itemTail,Encoding.Field.pair,e]
  | some v =>
    obtain ⟨a,r⟩ := v
    cases t : f.read r with
    | none => simp [tailOf,itemTail,body,fracField,Encoding.Field.pair,e,t]
    | some q => obtain ⟨v,s⟩ := q; simp [tailOf,itemTail,body,fracField,Encoding.Field.pair,e,t]

private theorem list_eq (p : Bool) (n : ℕ) (f : Encoding.Field T) (ok : T → Bool)
    (body : LabelReader.residual p n=itemTail f ok) (w : Bits) :
    SupportListCore.listResidual (tailOf p) n w=(FamilyTag.narrowList (fracField.pair f) (fun q => ok q.2) w).map Prod.snd := by
  obtain ⟨alg⟩ := weighted_item_reader p
  let g := fracField.pair f
  let test := fun q : Fraction × T => ok q.2
  have eq := tail_eq p n f ok body
  have same : SupportListCore.listResidual (tailOf p) n w=listTail g test w := by simp [SupportListCore.listResidual,listTail,eq,g,test]
  rw [same]; apply Option.ext; intro u; rw [validated_list_tail _ _ (eq ▸ alg.consumes n)]
  cases h : g.list.read w with
  | none => simp [FamilyTag.narrowList,g,test] at h ⊢; simp [h]
  | some v =>
    rcases v with ⟨xs,r⟩
    change (∃ ys,some (xs,r)=some (ys,u) ∧ ys.all test=true) ↔ (FamilyTag.narrowList g test w).map Prod.snd=some u
    cases cond : xs.all test <;> simp [FamilyTag.narrowList,h,cond,Prod.mk.injEq] <;> grind

private theorem singles_tail (n : ℕ) (w : Bits) :
    SupportListCore.listResidual (tailOf false) n w=(FamilyTag.narrowList singles (okSingle n) w).map Prod.snd := by
  refine list_eq false n intField (fun u => decide (u<n)) ?_ w
  funext t; cases e : readUInt t with
  | none => simp [LabelReader.residual,itemTail,intField,e]
  | some q => obtain ⟨u,z⟩ := q; simp [LabelReader.residual,itemTail,intField,e,valid]

private theorem pairs_tail (n : ℕ) (w : Bits) :
    SupportListCore.listResidual (tailOf true) n w=(FamilyTag.narrowList pairs (okPair n) w).map Prod.snd := by
  refine list_eq true n edgeField (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)) ?_ w
  funext t; cases e : readUInt t with
  | none => simp [LabelReader.residual,itemTail,edgeField,Encoding.Field.pair,intField,e]
  | some q =>
    obtain ⟨u,z⟩ := q; cases h : readUInt z with
    | none => simp [LabelReader.residual,itemTail,edgeField,Encoding.Field.pair,intField,e,h]
    | some q => obtain ⟨v,r⟩ := q; simp [LabelReader.residual,itemTail,edgeField,Encoding.Field.pair,intField,e,h,valid]

theorem weighted_syntax_machine : Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => [(data w).isSome])) := by
  obtain ⟨s⟩ := weighted_item_reader false
  obtain ⟨p⟩ := weighted_item_reader true
  obtain ⟨a⟩ := HeaderStage.raw_header_stage
  obtain ⟨b⟩ := SupportListCore.counted_item_stage false _ s
  obtain ⟨c⟩ := SupportListCore.counted_item_stage true _ p
  obtain ⟨d⟩ := ThresholdReader.fraction_syntax_stage
  obtain ⟨ab⟩ := stage_composition _ _ a b
  obtain ⟨abc⟩ := stage_composition _ _ ab c
  obtain ⟨abcd⟩ := stage_composition _ _ abc d
  have stage : Stage stages := abcd
  have agree (w : Bits) : (stages (ParserStage.initial w)).isSome=(data w).isSome := by
    simp only [stages,HeaderStage.header,HeaderStage.result,SupportListCore.cursorStep,ThresholdReader.passesTest,ParserStage.initial,setText,
      singles_tail,pairs_tail,Option.bind_map,Option.map_eq_bind,Option.bind_assoc,Option.bind_some,bind,pure,Function.comp_def,
      HeaderStage.value_of_binary_size,data,Bool.and_true]
    cases e : readUnary w with
    | none => rfl
    | some q =>
      obtain ⟨n,t⟩ := q
      cases a : FamilyTag.narrowList singles (okSingle n) t with
      | none => simp [a]
      | some q =>
        obtain ⟨xs,u⟩ := q; cases b : FamilyTag.narrowList pairs (okPair n) u with
        | none => simp [a,b]
        | some q =>
          obtain ⟨ys,v⟩ := q; cases l : readFraction v with
          | none => simp [a,b,l]
          | some q =>
            obtain ⟨lo,r⟩ := q; cases h : readFraction r with
            | none => simp [a,b,l,h]
            | some q => obtain ⟨hi,s⟩ := q; simp [a,b,l,h]; split <;> rfl
  simpa only [agree] using stage_predicate_machine _ stage

end WeightReader
end HYM072
