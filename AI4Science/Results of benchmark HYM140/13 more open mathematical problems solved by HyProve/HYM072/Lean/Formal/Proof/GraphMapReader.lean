import Formal.GraphMapReader
import Formal.Proof.RawExtension
import Formal.Proof.BoundedFamily
import Formal.Proof.GraphSize
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding Polynomial
private theorem un_tail : Maps (Format.plain ⟨ℕ,unarySize⟩ raw) raw Prod.snd := by
  let A := Format.plain ⟨ℕ,unarySize⟩ raw
  let s := fun z : A.Val => Function.update (fun _ : Unit => ([] : Bits)) () (A.bits z)
  let t := fun z : A.Val => Function.update (s z) () z.2
  have step : RegisterAction.PolyStage (fun z : A.Val => (A.bits z).length) s t := by
    apply RegisterAction.stage_instructions _ _ _ [.skipUnary ()]
    rintro ⟨n,w⟩
    simp [s,t,RegisterAction.straightEval,RegisterAction.Instruction.eval,A,Format.plain,raw,read_unary_code]
  obtain ⟨g,G,eq⟩ := RegisterAction.stage_from_input A.bits Prod.snd () () t step (by simp [t])
  exact from_machine _ _ _ _ G eq

private def rest (z : GraphWire) := uint z.2.1.length++graphSuffix z 0
private theorem header : Maps graphFormat raw rest := by
  have pre := reencode (A:=graphFormat) (B:=Format.plain ⟨ℕ,unarySize⟩ raw) (f:=fun z => (z.1,rest z)) (by
    intro z; simp [graphFormat,graphField,Field.pair,Field.list,unaryField,fracField,Format.plain,raw,rest,graphSuffix,List.append_assoc])
  exact compose pre un_tail

theorem graph_qubits_map : Maps graphFormat natural Prod.fst := by
  have result := sub_map (sub_map (word_length graphFormat) (compose header (word_length raw))) (constant graphFormat natural 1)
  convert result using 1
  funext z
  simp [graphFormat,graphField,Field.pair,Field.list,unaryField,unarySize,fracField,raw,rest,graphSuffix,Function.comp_def]
  omega

private theorem startPair : Maps graphFormat (natural.plain raw) (fun z => (z.2.1.length,graphSuffix z 0)) := read_bits header

theorem graph_count_map : Maps graphFormat natural (fun z => z.2.1.length) := compose startPair (number_parts raw).1

theorem graph_source_map : Maps graphFormat raw (fun z => graphSuffix z 0) := compose startPair (number_parts raw).2

theorem graph_count_small : Small graphFormat (fun z => z.2.1.length) := by
  refine ⟨X,fun z => ?_⟩
  rw [eval_X]
  apply (graph_size_fields (graphField.write z) z _).2.2.1
  simp [Field.decode,show graphField.read (graphField.write z)=some (z,[]) by simpa using graph_codec z []]

theorem graph_cursor_map {A : Format} {q : A.Val→GraphWire} (Q : Maps A graphFormat q)
    {j : A.Val→ℕ} (J : Maps A natural j) (limit : ∀ x,j x≤(q x).2.1.length) :
    Maps A raw (fun x => graphSuffix (q x) (j x)) := by
  let Z := (A.pair natural).pair raw
  obtain ⟨g,G,eq⟩ := extend_maps (number_parts raw).2
  have tail (n : ℕ) (w : Bits) : g (uint n++w)=w := eq (n,w)
  have cur := second (A.pair natural) raw
  have base := first (A.pair natural) raw
  have allow := less (right_map base) (compose (compose (left_map base) Q) graph_count_map)
  have step := choose allow (compose (compose cur G) G) cur
  apply family_recursion A raw _ J (small_dom (small_comp Q graph_count_small) limit) (fun x i => graphSuffix (q x) i)
    (compose Q graph_source_map) _ step
  · intro x i hi
    change (if decide (i<(q x).2.1.length) then g (g (graphSuffix (q x) i)) else graphSuffix (q x) i)=_
    by_cases h : i<(q x).2.1.length
    · rw [if_pos (by simpa using h)]
      have cons := List.getElem_cons_drop h
      unfold graphSuffix
      rw [←cons,List.flatMap_cons]
      simp only [edgeField,Field.pair,intField,List.append_assoc,tail]
    · simp [h,graphSuffix,List.drop_eq_nil_of_le (Nat.le_of_not_lt h),List.drop_eq_nil_of_le (show (q x).2.1.length≤(i+1) from by omega)]
  · obtain ⟨P,p⟩ := small_bits (compose Q graph_source_map)
    refine ⟨P,fun x i _ => ?_⟩
    refine le_trans ?_ (p x)
    change ((List.drop i _).flatMap _++_).length≤((List.drop 0 _).flatMap _++_).length
    simp only [List.drop_zero,List.length_append,Nat.add_le_add_iff_right]
    have h := List.take_append_drop i (q x).2.1
    conv_rhs => rw [←h,List.flatMap_append,List.length_append]
    omega
end HYM072.PolynomialMaps
