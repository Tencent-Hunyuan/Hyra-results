import Formal.FamilySyntax
import Formal.Proof.FamilyList
import Formal.Proof.OccurrenceDecision
import Formal.Proof.WireLength
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FamilyTag
open Encoding ParserStage LabelReader BitArithmetic Polynomial CountedReader

theorem family_wire_exact (A : Alphabet) : (wire A).Exact := by
  have ui : intField.Exact := uint_decode_exact
  exact field_pair_exact unary_decode_exact (field_pair_exact (field_list_exact (field_pair_exact (tag_field_exact _).1 ui))
    (field_pair_exact (field_list_exact (field_pair_exact (tag_field_exact _).1 (field_pair_exact ui ui)))
    (field_pair_exact fraction_decode_exact fraction_decode_exact)))

private theorem labelled_tail_eq (p : Bool) (d : ℕ) (allow : Bits → Bool) (n : ℕ) (f : Encoding.Field T) (ok : T → Bool)
    (body : LabelReader.residual p n=itemTail f ok) :
    FamilyTag.residual p d allow n=itemTail ((field d).pair f) (fun q => allow q.1.val && ok q.2) := by
  funext w
  cases t : splitTag d w with
  | none => simp [FamilyTag.residual,accept,itemTail,field,Encoding.Field.pair,t]
  | some t₀ =>
    rcases t₀ with ⟨a,u⟩
    cases h : f.read u with
    | none => cases tag : allow a.val <;> simp [FamilyTag.residual,accept,itemTail,body,field,Encoding.Field.pair,t,h,tag]
    | some z =>
      rcases z with ⟨x,v⟩
      cases tag : allow a.val <;> cases label : ok x <;> simp [FamilyTag.residual,accept,itemTail,body,field,Encoding.Field.pair,t,h,tag,label]

private theorem list_eq (p : Bool) (d : ℕ) (allow : Bits → Bool) (n : ℕ) (f : Encoding.Field T) (ok : T → Bool)
    (body : LabelReader.residual p n=itemTail f ok) (w : Bits) :
    listResidual p d allow n w=(narrowList ((field d).pair f) (fun q => allow q.1.val && ok q.2) w).map Prod.snd := by
  have eq := labelled_tail_eq p d allow n f ok body
  let g := (field d).pair f
  let test := fun q : Tag d × T => allow q.1.val && ok q.2
  have same : listResidual p d allow n w=listTail g test w := by simp [listResidual,listTail,eq,g,test]
  rw [same]; apply Option.ext; intro u; rw [validated_list_tail _ _ (eq ▸ item_consumes p d allow n)]
  cases h : g.list.read w with
  | none => simp [narrowList,g,test] at h ⊢; simp [h]
  | some pair =>
    rcases pair with ⟨xs,v⟩
    change (∃ ys, some (xs,v)=some (ys,u) ∧ ys.all test=true) ↔ _
    change ((∃ ys, some (xs,v)=some (ys,u) ∧ ys.all test=true) ↔ (narrowList g test w).map Prod.snd=some u)
    cases cond : xs.all test <;> simp [narrowList,h,cond,Prod.mk.injEq] <;> grind

theorem tagged_single_tail (A : Alphabet) (n : ℕ) (w : Bits) :
    listResidual false A.singles A.singleOK n w=(narrowList (singleField A) (singleValid A n) w).map Prod.snd := by
  refine list_eq false _ _ n intField (fun u => decide (u<n)) ?_ w
  funext t; cases e : readUInt t with
  | none => simp [LabelReader.residual,itemTail,intField,e]
  | some q => obtain ⟨u,z⟩ := q; simp [LabelReader.residual,itemTail,intField,e,valid]

theorem tagged_pair_tail (A : Alphabet) (n : ℕ) (w : Bits) :
    listResidual true A.pairs A.pairOK n w=(narrowList (pairField A) (pairValid A n) w).map Prod.snd := by
  refine list_eq true _ _ n edgeField (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2)) ?_ w
  funext t; cases e : readUInt t with
  | none => simp [LabelReader.residual,itemTail,edgeField,Encoding.Field.pair,intField,e]
  | some q =>
    obtain ⟨u,z⟩ := q; cases h : readUInt z with
    | none => simp [LabelReader.residual,itemTail,edgeField,Encoding.Field.pair,intField,e,h]
    | some q => obtain ⟨v,r⟩ := q; simp [LabelReader.residual,itemTail,edgeField,Encoding.Field.pair,intField,e,h,valid]

theorem tagged_prefix_stage (A : Alphabet) : Nonempty (Stage (prefixStages A)) := by
  obtain ⟨a⟩ := HeaderStage.raw_header_stage
  obtain ⟨b⟩ := tagged_list_stage false A.singles A.singleOK
  obtain ⟨c⟩ := tagged_list_stage true A.pairs A.pairOK
  obtain ⟨ab⟩ := stage_composition _ _ a b
  exact stage_composition _ _ ab c

theorem tagged_precheck (A : Alphabet) (Q : Polynomial ℚ) (w : Bits) :
    (stages A Q (initial w)).isSome=(checked A Q w).isSome := by
  simp only [stages,prefixStages,HeaderStage.header,HeaderStage.result,cursorStep,ThresholdReader.passes,ParserStage.initial,setText,
    tagged_single_tail,tagged_pair_tail,Option.bind_map,Option.map_eq_bind,Option.bind_assoc,Option.bind_some,bind,pure,Function.comp_def,
    HeaderStage.value_of_binary_size,checked]
  cases e : readUnary w with
  | none => rfl
  | some u =>
    obtain ⟨n,t⟩ := u
    cases a : narrowList (singleField A) (singleValid A n) t with
    | none => simp [a]
    | some u =>
      obtain ⟨xs,v⟩ := u
      cases b : narrowList (pairField A) (pairValid A n) v with
      | none => simp [a,b]
      | some u =>
        obtain ⟨ys,u⟩ := u
        cases l : readFraction u with
        | none => simp [a,b,l]
        | some u =>
          obtain ⟨lo,r⟩ := u
          cases h : readFraction r with
          | none => simp [a,b,l,h]
          | some u =>
            obtain ⟨hi,s⟩ := u
            simp [a,b,l,h]; split <;> rfl

end FamilyTag
end HYM072
