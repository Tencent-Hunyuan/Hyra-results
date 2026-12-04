import Formal.GraphMapReader
import Formal.BoundedFamily
import Formal.PortDyadicWords
import Formal.Proof.GraphMapReader
import Formal.Proof.DigitMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding Polynomial
private theorem fraction_split (B : Format) :
    Maps (fractionFormat.plain B) (bit.plain (natural.plain (natural.plain B)))
      (fun z => (z.1.negative,z.1.numerator,z.1.denominator,z.2)) := by
  exact reencode (by intro z; simp [fractionFormat,Format.plain,Fraction.bits,bit,natural,List.append_assoc])

theorem fraction_parts (B : Format) :
    Maps (fractionFormat.plain B) fractionFormat Prod.fst ∧ Maps (fractionFormat.plain B) B Prod.snd := by
  have s := fraction_split B
  have sg := compose s (first_bit _)
  have ns := compose s (after_bit _)
  have num := compose ns (number_parts _).1
  have ds := compose ns (number_parts _).2
  have den := compose ds (number_parts _).1
  have last := compose ds (number_parts B).2
  refine ⟨?_,last⟩
  apply read_bits
  convert append_maps (as_bits sg) (append_maps (as_bits num) (as_bits den)) using 1
  funext z
  simp [fractionFormat,Fraction.bits,Function.comp_def,bit,natural]

theorem fraction_fields :
    Maps fractionFormat bit Fraction.negative ∧ Maps fractionFormat natural Fraction.numerator ∧
      Maps fractionFormat natural Fraction.denominator := by
  have pad := reencode (A:=fractionFormat) (B:=fractionFormat.plain raw) (f:=fun q => (q,[])) (by simp [Format.plain,raw])
  have s := compose pad (fraction_split raw)
  have ns := compose s (after_bit _)
  have a := compose s (first_bit _)
  have b := compose ns (number_parts _).1
  have c := compose (compose ns (number_parts _).2) (number_parts raw).1
  exact ⟨a,b,c⟩

theorem graph_threshold_maps : Maps graphFormat fractionFormat (fun z => z.2.2.1) ∧
    Maps graphFormat fractionFormat (fun z => z.2.2.2) := by
  have endMap := graph_cursor_map (identity graphFormat) graph_count_map (fun _ => le_rfl)
  have both : Maps graphFormat (fractionFormat.plain fractionFormat) (fun z => z.2.2) := by
    apply read_bits
    simpa [graphSuffix,Format.plain,fractionFormat,Function.comp_def] using endMap
  exact ⟨compose both (fraction_parts _).1,compose both (fraction_parts _).2⟩

theorem graph_edge_item : Maps (graphFormat.pair natural) edgelabel
    (fun z => (z.1.2.1.drop z.2).headD (0,0)) := by
  let A := graphFormat.pair natural
  have q := first graphFormat natural
  have j := second graphFormat natural
  have m := compose q graph_count_map
  have i := min_map j m
  have cursor := graph_cursor_map q i (fun _ => Nat.min_le_right ..)
  have enabled := less j m
  have safe := choose enabled cursor (constant A raw (uint 0++uint 0))
  let e := fun z : A.Val => (z.1.2.1.drop z.2).headD (0,0)
  let tail := fun z : A.Val => if z.2<z.1.2.1.length then graphSuffix z.1 (z.2+1) else []
  have rep : Maps A (natural.plain (natural.plain raw)) (fun z => ((e z).1,(e z).2,tail z)) := by
    apply read_bits
    convert safe using 1
    funext z
    by_cases h : z.2<z.1.2.1.length
    · simp only [Function.comp_apply,decide_eq_true_eq,Prod.fst,Prod.snd,if_pos h,min_eq_left h.le,tail,e,Format.plain,natural,raw,id_eq]
      have cons := List.getElem_cons_drop h
      unfold graphSuffix
      simp only [←cons,List.headD_cons,List.flatMap_cons,edgeField,Field.pair,intField,List.append_assoc]
    · simp [tail,e,h,Format.plain,natural,raw,Function.comp_def,List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]
  exact pair (compose rep (number_parts _).1) (compose (compose rep (number_parts _).2) (number_parts _).1)

theorem graph_edges_map : Maps graphFormat (sequence edgelabel) (fun z => z.2.1) := by
  obtain ⟨P,p⟩ := graph_count_small
  have result := list_range graphFormat edgelabel _ graph_edge_item _ graph_count_map P p
  convert result using 1
  funext z
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp [List.headD_eq_head?_getD,List.head?_drop,hi]
end HYM072.PolynomialMaps
