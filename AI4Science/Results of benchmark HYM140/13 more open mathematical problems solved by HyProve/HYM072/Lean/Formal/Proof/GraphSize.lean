import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
import Formal.Proof.GraphWire
import Formal.Proof.ExpansionSize
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem graph_exact_decoder : graphField.Exact := by
  have ui : intField.Exact := uint_decode_exact
  exact field_pair_exact (a := unaryField) unary_decode_exact
    (field_pair_exact (field_list_exact (field_pair_exact ui ui))
    (field_pair_exact fraction_decode_exact fraction_decode_exact))

theorem graph_size_fields (w : Bits) (z : GraphWire) (read : graphField.decode w = some z) :
    0 < w.length ∧ z.1 ≤ w.length ∧ z.2.1.length ≤ w.length ∧
    z.2.2.1.bits.length ≤ w.length ∧ z.2.2.2.bits.length ≤ w.length := by
  rw [decode_exact graph_exact_decoder _ _ read]
  obtain ⟨n,es,a,b⟩ := z
  have hc (l : List EdgeLabel) : l.length ≤ (l.flatMap edgeField.write).length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      have h : 0 < (edgeField.write e).length := by simp [edgeField,Field.pair,intField,uint_size]
      omega
  have hh := hc es
  simp only [graphField,Field.pair,Field.list,unaryField,unarySize,fracField,List.length_append,
    List.length_replicate,List.length_singleton]
  omega

theorem label_cost (es : List EdgeLabel) (n : ℕ)
    (h : ∀ e ∈ es, e.1<n ∧ e.2<n) :
    (es.flatMap edgeField.write).length ≤ es.length*(4*n+6) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have he := h e List.mem_cons_self
    have h₁ := crude_uint_size e.1
    have h₂ := crude_uint_size e.2
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    change (uint e.1 ++ uint e.2).length + _ ≤ _
    rw [List.length_append]; omega

theorem encoded_replication_size (w : Bits) (z : GraphWire) (k : ℕ) (hk : 0<k)
    (read : graphField.decode w = some z) (hz : legalGraph z) :
    (graphField.write (graphCopies z w.length k)).length ≤ 40*(k*w.length)^2 := by
  obtain ⟨hL,hn,hm,ha,hb⟩ := graph_size_fields _ _ read
  obtain ⟨valid,hlen⟩ := graph_copy_legality z hz w.length k hk
  let y := graphCopies z w.length k
  let P := k*w.length
  have hsize : y.1 = P := by dsimp [y,graphCopies,P]; rw [max_eq_right hn]
  have hp : 1≤P := Nat.mul_pos hk hL
  have hl : w.length ≤ P := Nat.le_mul_of_pos_left _ hk
  have hkp : k ≤ P := Nat.le_mul_of_pos_right _ hL
  have nedge : y.2.1.length ≤ P := hlen.trans_le (Nat.mul_le_mul_left _ hm)
  have he := label_cost y.2.1 y.1 (fun e h => ⟨(valid.2.1 e h).1,(valid.2.1 e h).2.1⟩)
  rw [hsize] at he
  have lc : (y.2.1.flatMap edgeField.write).length ≤ P*(4*P+6) := he.trans (Nat.mul_le_mul_right _ nedge)
  have ea := affine_threshold_bits k z.2.2.1 0
  have eb := affine_threshold_bits k z.2.2.2 0
  change (graphField.write y).length ≤ 40*P^2
  change (unarySize y.1 ++ ((uint y.2.1.length ++ y.2.1.flatMap edgeField.write) ++
    (y.2.2.1.bits ++ y.2.2.2.bits))).length ≤ _
  simp only [List.length_append,unarySize,List.length_replicate,List.length_singleton,hsize]
  have hcount := crude_uint_size y.2.1.length
  have ht : y.2.2.1.bits.length + y.2.2.2.bits.length ≤ 12*P+10 := by
    change (affineThreshold k z.2.2.1 0).bits.length + (affineThreshold k z.2.2.2 0).bits.length ≤ _
    simp only [Int.natAbs_zero,Nat.add_zero] at ea eb
    omega
  nlinarith only [ht,hp,lc,hcount,nedge,Nat.le_self_pow (by decide : 2≠0) P]

end HYM072
