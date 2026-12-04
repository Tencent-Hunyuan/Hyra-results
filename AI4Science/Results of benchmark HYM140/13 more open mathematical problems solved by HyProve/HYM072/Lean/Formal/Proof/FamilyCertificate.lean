import Formal.FamilySyntax
import Formal.Proof.FamilySyntax
import Formal.Proof.SimulatorPacket
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FamilyTag
open Encoding ParserStage Polynomial BitArithmetic Turing

private theorem single_codec (A : Alphabet) : (singleField A).list.Lawful := by
  apply field_list_lawful (field_pair_lawful (b:=intField) (tag_field_exact _).2 read_uint_code)
  intro x; simp [Encoding.Field.pair,intField,uint,unarySize]

private theorem pair_codec (A : Alphabet) : (pairField A).list.Lawful := by
  apply field_list_lawful (field_pair_lawful (tag_field_exact _).2 (field_pair_lawful (a:=intField) (b:=intField) read_uint_code read_uint_code))
  intro x; simp [Encoding.Field.pair,edgeField,intField,uint,unarySize,List.append_assoc]

theorem family_wire_lawful (A : Alphabet) : (wire A).Lawful :=
  field_pair_lawful read_unary_code (field_pair_lawful (single_codec A)
    (field_pair_lawful (pair_codec A) (field_pair_lawful read_fraction_code read_fraction_code)))

theorem narrow_spec (f : Encoding.Field T) (test : T → Bool) (w : Bits) (xs : List T) (u : Bits) :
    narrowList f test w=some (xs,u) ↔ f.list.read w=some (xs,u) ∧ xs.all test=true := by
  cases h : f.list.read w with
  | none => simp [narrowList,h]
  | some z => rcases z with ⟨ys,t⟩; cases e : ys.all test <;> simp [narrowList,h,e] <;> grind

theorem narrow_written (f : Encoding.Field T) (law : f.list.Lawful) (test : T → Bool) (xs : List T) (t : Bits) (h : xs.all test=true) :
    narrowList f test (f.list.write xs++t)=some (xs,t) := (narrow_spec ..).mpr ⟨law xs t,h⟩

private theorem wire_eq (A : Alphabet) (z : Instance A) (rest : Bits) :
    (wire A).write z++rest=unarySize z.1++((singleField A).list.write z.2.1++
      ((pairField A).list.write z.2.2.1++(z.2.2.2.1.bits++z.2.2.2.2.bits++rest))) := by
  simp [wire,instanceField,Encoding.Field.pair,unaryField,fracField,List.append_assoc]

theorem family_checked_iff (A : Alphabet) (Q : Polynomial ℚ) (c : nonnegativeCoeffs Q) (w : Bits) (z : Instance A) :
    checked A Q w=some z ↔ (wire A).decode w=some z ∧ legal A z ∧
      1≤(z.2.2.2.2.value-z.2.2.2.1.value)*Q.eval (w.length:ℚ) := by
  constructor
  · intro h
    obtain ⟨⟨n,t⟩,header,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨xs,u⟩,s,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ys,v⟩,p,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a,r⟩,l,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,rest⟩,hi,h⟩ := Option.bind_eq_some_iff.mp h
    change (if rest.isEmpty && decide (1≤Q.eval (w.length:ℚ)*(b.value-a.value)) then some (n,xs,ys,a,b) else none)=some z at h
    split at h
    · rename_i good; obtain rfl := Option.some.inj h
      obtain ⟨empty,num⟩ := Bool.and_eq_true_iff.mp good
      have g := of_decide_eq_true num
      have zero : rest=[] := List.isEmpty_iff.mp empty; subst rest
      obtain ⟨single,one⟩ := (narrow_spec ..).mp s
      obtain ⟨pair,two⟩ := (narrow_spec ..).mp p
      have nn : 0≤Q.eval (w.length:ℚ) := by rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (c _) (by positivity)
      refine ⟨?_,⟨one,two,?_⟩,by simpa only [mul_comm] using g⟩
      · simp [wire,instanceField,Encoding.Field.decode,Encoding.Field.pair,unaryField,fracField,header,single,pair,l,hi]
      · change a.value<b.value; by_contra! neg
        have := mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr neg); linarith
    · contradiction
  · rintro ⟨h,legal,g⟩
    have bytes := decode_exact (family_wire_exact A) _ _ h
    let t := z.2.2.2.1.bits++z.2.2.2.2.bits
    let p := (pairField A).list.write z.2.2.1++t
    have single := narrow_written _ (single_codec A) _ z.2.1 p legal.1
    have pair := narrow_written _ (pair_codec A) _ z.2.2.1 t legal.2.1
    have encoded : w=unarySize z.1++((singleField A).list.write z.2.1++p) := bytes.trans (by simpa [p,t] using wire_eq A z [])
    have cut : readUnary w=some (z.1,(singleField A).list.write z.2.1++p) := encoded ▸ read_unary_code _ _
    have lo : readFraction t=some (z.2.2.2.1,z.2.2.2.2.bits) := read_fraction_code _ _
    have hi : readFraction z.2.2.2.2.bits=some (z.2.2.2.2,[]) := by simpa using read_fraction_code z.2.2.2.2 []
    have test : 1≤Q.eval (w.length:ℚ)*(z.2.2.2.2.value-z.2.2.2.1.value) := by rwa [mul_comm]
    change narrowList _ _ p=some (z.2.2.1,t) at pair
    simp [checked,cut,single,pair,lo,hi,test]

theorem family_source_length (A : Alphabet) (w : Bits) (z : Instance A) (read : (wire A).decode w=some z) : 0<w.length := by
  rw [decode_exact (family_wire_exact A) _ _ read]; simp [wire,instanceField,Encoding.Field.pair,unaryField,unarySize]

theorem family_threshold_suffix (A : Alphabet) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ z : Instance A,legal A z → ∀ rest,
      g ((wire A).write z++rest)=z.2.2.2.1.bits++z.2.2.2.2.bits++rest := by
  obtain ⟨stage⟩ := tagged_prefix_stage A
  let T := {z : Instance A // legal A z} × Bits
  let enc := fun b : T => (wire A).write b.1.val++b.2
  let ans := fun b : T => b.1.val.2.2.2.1.bits++b.1.val.2.2.2.2.bits++b.2
  obtain ⟨f,tm,ok⟩ := StackProgram.polynomial_extension_on_encodings stage.code (.inl .text) (.inl .text) good stage.cost enc ans (by
    rintro ⟨⟨z,hz⟩,rest⟩
    let raw := (wire A).write z++rest
    let t := z.2.2.2.1.bits++z.2.2.2.2.bits++rest
    let p := (pairField A).list.write z.2.2.1++t
    let s := (singleField A).list.write z.2.1++p
    have single := narrow_written _ (single_codec A) _ z.2.1 p hz.1
    have pair := narrow_written _ (pair_codec A) _ z.2.2.1 t hz.2.1
    have hdr : readUnary raw=some (z.1,s) := by dsimp only [raw]; rw [wire_eq]; exact read_unary_code _ _
    change narrowList _ _ p=some (z.2.2.1,t) at pair
    have data : ∃ d,prefixStages A (ParserStage.initial raw)=some d ∧ d .text=t := by
      simp [prefixStages,HeaderStage.header,cursorStep,ParserStage.initial,HeaderStage.result,setText,hdr,
        HeaderStage.value_of_binary_size,tagged_single_tail,tagged_pair_tail,s,single,pair]
    obtain ⟨d,eq,ans⟩ := data
    have bound : bounded (ParserStage.initial raw) raw.length := by intro i; cases i <;> simp [ParserStage.initial]
    obtain ⟨y,j,hj,run,post⟩ := stage.runs _ _ bound
    rw [eq] at post
    have entry : ParserStage.fresh (W:=stage.W) (ParserStage.initial raw)=Function.update (fun _ => []) (.inl Shared.text) raw := by
      funext k; rcases k with k|k; cases k <;> rfl; rfl
    rw [entry] at run; exact ⟨y,j,hj,run,(post.2.1 .text).trans ans⟩)
  exact ⟨f,tm,fun z hz rest => ok (⟨z,hz⟩,rest)⟩

end FamilyTag
end HYM072
