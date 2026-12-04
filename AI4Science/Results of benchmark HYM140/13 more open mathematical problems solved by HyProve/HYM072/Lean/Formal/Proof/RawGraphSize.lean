import Formal.OccurrenceOutputSize
import Formal.PromisePolynomial
import Formal.Proof.OccurrenceOutputSize
import Formal.Proof.PromisePolynomial
import Mathlib.Tactic
namespace HYM072
open Polynomial Encoding

theorem occurrence_threshold_lengths (w : Bits) (z : OccWire) (read : occField.decode w=some z) :
    z.2.2.2.1.bits.length ≤ w.length ∧ z.2.2.2.2.bits.length ≤ w.length := by
  rw [decode_exact occurrence_exact _ _ read]
  obtain ⟨_,_,_,a,b⟩ := z
  simp only [occField,instanceField,Field.pair,fracField,List.length_append]
  omega

theorem labelled_graph_length (z : GraphWire) (h : legalGraph z) :
    (graphField.write z).length ≤ z.1+1+(2*(z.2.1.length+1)+1)+z.2.1.length*(4*z.1+6)+
      z.2.2.1.bits.length+z.2.2.2.bits.length := by
  have he := label_cost z.2.1 z.1 (fun e h' => ⟨(h.2.1 _ h').1,(h.2.1 _ h').2.1⟩)
  have hc := crude_uint_size z.2.1.length
  simp only [graphField,Field.pair,Field.list,unaryField,unarySize,fracField,List.length_append,
    List.length_replicate,List.length_singleton]
  omega

theorem raw_graph_polynomial_size (P : ℚ[X]) (rpos : ∀ n : ℕ, 0 < n → 1 ≤ P.eval (n:ℚ))
    (mono : Monotone (fun n : ℕ => P.eval (n:ℚ))) (w : Bits) :
    let R := naturalMajorant P
    (rawOccurrenceGraph (fun n => P.eval (n:ℚ)) w).length ≤ (occurrenceWirePoly R).eval w.length := by
  let N := w.length
  let R := naturalMajorant P
  let f := fun n : ℕ => P.eval (n:ℚ)
  cases pass : checkedOccurrence f w with
  | none =>
    rw [rawOccurrenceGraph,occurrence_guard_fallback _ _ _ pass]
    have fixed : (graphField.write (2,[],fractionOf 0,fractionOf 1)).length ≤ 100 := by decide
    apply fixed.trans
    unfold occurrenceWirePoly
    simp only [eval_add,eval_ofNat]
    omega
  | some z =>
    obtain ⟨read,_,prod⟩ := (occurrence_precheck_iff _ _ _).mp pass
    obtain ⟨hN,hn,count⟩ := occurrence_wire_counts w z read
    obtain ⟨ha,hb⟩ := occurrence_threshold_lengths w z read
    let a := z.2.2.2.1
    let b := z.2.2.2.2
    let as := linearLabels z.1 z.2.1
    let es := pairLabels z.1 z.2.2.1
    have hm : as.length ≤ N := (List.length_filterMap_le ..).trans (by dsimp [N]; omega)
    have hM : es.length ≤ N := (List.length_filterMap_le ..).trans (by dsimp [N]; omega)
    have pos : 0 < f N := zero_lt_one.trans_le (rpos _ hN)
    have gap : 1/f N ≤ b.value-a.value := (div_le_iff₀ pos).mpr (by simpa [mul_comm] using prod)
    have hg : 0 < b.value-a.value := (one_div_pos.mpr pos).trans_le gap
    have inv := ((div_le_iff₀ hg).mpr (show 1 ≤ f N*(b.value-a.value) by simpa [mul_comm] using prod)).trans (natural_majorant_bound P N)
    have leg := (occurrence_to_graph N a.value b.value as.get (fun j => (es.get j).1) (fun j => (es.get j).2)
      (fun _ => f N) monotone_const (fun _ => rpos _ hN) hN hm hM gap).1
    obtain ⟨vc,ec,ab,bb⟩ := occurrence_output_resources N R a b as.get (fun j => (es.get j).1) (fun j => (es.get j).2)
      hN hn hm hM hg inv ha hb
    change (guardOccurrenceReduction f (simulateWire N) w).length ≤ _
    simp only [guardOccurrenceReduction,pass]
    apply (labelled_graph_length (simulateWire N z) leg).trans
    simp only [occurrenceWirePoly,eval_add,eval_mul,eval_ofNat,eval_one]
    apply le_trans _ (Nat.le_add_right _ 100)
    gcongr <;> first | exact vc | exact ec | exact ab | exact bb
end HYM072
