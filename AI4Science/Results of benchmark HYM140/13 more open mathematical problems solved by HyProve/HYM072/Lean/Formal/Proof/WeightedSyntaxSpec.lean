import Formal.WeightedSyntaxSpec
import Formal.Proof.WeightedSyntax
import Mathlib.Tactic
namespace HYM072.WeightReader
open Encoding

theorem data_iff (w : Bits) (z : WeightedWire) : data w=some z ↔ weightedField.decode w=some z ∧ labelsValid z := by
  constructor
  · intro h
    obtain ⟨⟨n,t⟩,header,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨xs,u⟩,s,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ys,v⟩,p,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a,r⟩,l,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,rest⟩,hi,h⟩ := Option.bind_eq_some_iff.mp h
    change (if rest.isEmpty then some (n,xs,ys,a,b) else none)=some z at h
    split at h
    · rename_i e; obtain rfl := Option.some.inj h
      have zero := List.isEmpty_iff.mp e; subst rest
      obtain ⟨s,one⟩ := (FamilyTag.narrow_spec ..).mp s
      obtain ⟨p,two⟩ := (FamilyTag.narrow_spec ..).mp p
      refine ⟨?_,one,two⟩
      change (unaryField.pair (singles.list.pair (pairs.list.pair (fracField.pair fracField)))).decode w=_
      simp [Encoding.Field.decode,Encoding.Field.pair,unaryField,fracField,s,p,l,hi,header]
    · contradiction
  · rintro ⟨read,one,two⟩
    have singleLaw : singles.list.Lawful := by
      apply field_list_lawful (field_pair_lawful (a:=fracField) (b:=intField) read_fraction_code read_uint_code)
      intro q; simp [Encoding.Field.pair,fracField,Fraction.bits]
    have pairLaw : pairs.list.Lawful := by
      apply field_list_lawful (field_pair_lawful (a:=fracField) (b:=edgeField) read_fraction_code
        (field_pair_lawful (a:=intField) (b:=intField) read_uint_code read_uint_code))
      intro q; simp [Encoding.Field.pair,fracField,Fraction.bits]
    let t := z.2.2.2.1.bits++z.2.2.2.2.bits
    let p := pairs.list.write z.2.2.1++t
    have bs := FamilyTag.narrow_written _ singleLaw _ _ p one
    have bp : FamilyTag.narrowList pairs (okPair z.1) p=some (z.2.2.1,t) := FamilyTag.narrow_written _ pairLaw _ _ t two
    have raw : w=unarySize z.1++(singles.list.write z.2.1++p) := (decode_exact weighted_exact _ _ read).trans (by
      simp [weightedField,instanceField,Encoding.Field.pair,unaryField,fracField,p,t,singles,pairs,List.append_assoc])
    have hdr : readUnary w=some (z.1,singles.list.write z.2.1++p) := raw ▸ read_unary_code _ _
    have lo : readFraction t=some (z.2.2.2.1,z.2.2.2.2.bits) := read_fraction_code _ _
    have hi : readFraction z.2.2.2.2.bits=some (z.2.2.2.2,[]) := by simpa using read_fraction_code z.2.2.2.2 []
    simp [data,hdr,bs,bp,lo,hi]

end HYM072.WeightReader
