import Formal.GraphWire
import Formal.Proof.Expansion
import Formal.Proof.WireLength
import Formal.Proof.Promises
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem graph_check_correct (z : GraphWire) : graphCheck z = true ↔ legalGraph z := by
  rcases z with ⟨n,es,a,b⟩
  simp [graphCheck,legalGraph,validPair,List.all_eq_true,and_assoc,Prod.forall]

private theorem block_injective (d j : ℕ) : Function.Injective (blockLabel d j) := by
  rintro ⟨u,v⟩ ⟨p,q⟩ h
  simpa [blockLabel] using h

theorem graph_copy_legality (z : GraphWire) (hz : legalGraph z) (L k : ℕ) (hk : 0<k) :
    legalGraph (graphCopies z L k) ∧ (graphCopies z L k).2.1.length = k*z.2.1.length := by
  rcases z with ⟨n,es,a,b⟩
  obtain ⟨nodup,valid,ab⟩ := hz
  let d := max n L
  have hd : n≤d := le_max_left .. 
  have bound (i u : ℕ) (hu : u<n) : i*d+u < (i+1)*d := by rw [Nat.add_mul,Nat.one_mul]; omega
  have disj (i j : ℕ) (ne : i≠j) : List.Disjoint (es.map (blockLabel d i)) (es.map (blockLabel d j)) := by
    rintro _ h₁ h₂
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp h₂
    have e := congrArg Prod.fst eq
    change j*d+v.1 = i*d+u.1 at e
    have ub := bound i u.1 (valid u hu).1
    have vb := bound j v.1 (valid v hv).1
    rcases lt_or_gt_of_ne ne with h|h
    · have hstep : (i+1)*d ≤ j*d := Nat.mul_le_mul_right d h
      omega
    · have hstep : (j+1)*d ≤ i*d := Nat.mul_le_mul_right d h
      omega
  refine ⟨⟨List.nodup_flatMap.mpr ⟨fun j _ => nodup.map (block_injective d j),
    (List.nodup_range (n := k)).imp (fun {i j} h => disj i j h)⟩,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have hlim := Nat.mul_le_mul_right d (List.mem_range.mp hj)
    obtain ⟨u₁,v₁,v₂⟩ := valid _ hv
    exact ⟨(bound j _ u₁).trans_le hlim,(bound j _ v₁).trans_le hlim,by simpa [blockLabel] using v₂⟩
  · change (affineThreshold k a 0).value < (affineThreshold k b 0).value
    simp [affine_threshold_value]; exact mul_lt_mul_of_pos_left ab (by exact_mod_cast hk)
  · simp [graphCopies,List.length_flatMap]

theorem graph_raw_normalization {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i, 0 ≤ c i)
    (K : ℕ) (γ : ℚ) (hk : 1 ≤ K) (hg : 0<γ) (hK : (∑ i,c i)/γ ≤ K)
    (hpos : ∀ n, 0 < n → 0 < evalCoeffs c n) (w : Bits) :
    ∃ z, graphField.decode (rawCopies (evalCoeffs c) (copyCount K r) γ w) = some z ∧
      legalGraph z ∧ 1/γ ≤ z.2.2.2.value-z.2.2.1.value := by
  let f : GraphWire := (2,[],fractionOf 0,fractionOf (⌈1/γ⌉₊ : ℕ))
  have fallback : legalGraph f ∧ 1/γ ≤ f.2.2.2.value-f.2.2.1.value := by
    have h := Nat.le_ceil ((1:ℚ)/γ)
    have pos : (0:ℚ)<1/γ := by positivity
    simp [f,legalGraph,fractionOf_value]
    exact ⟨hg,by simpa [one_div] using h⟩
  cases he : graphField.decode w with
  | none => exact ⟨f,by simpa [rawCopies,he,f] using decode_written graph_codec f,fallback⟩
  | some z =>
    by_cases h : graphCheck z = true ∧ 1/evalCoeffs c w.length ≤ z.2.2.2.value-z.2.2.1.value
    · have hk' : 0 < copyCount K r w.length := by unfold copyCount; positivity
      have hn : 0 < w.length := by
        cases w with
        | nil => simp [graphField, Field.decode,Field.pair,unaryField,readUnary] at he
        | cons => simp
      have hgap := replication_gap c hc γ _ hg K w.length hK (hpos _ hn) h.2
      refine ⟨graphCopies z w.length (copyCount K r w.length),?_,(graph_copy_legality z ((graph_check_correct _).mp h.1) w.length _ hk').1,?_⟩
      · have pass : (graphCheck z && decide (1/evalCoeffs c w.length ≤ z.2.2.2.value-z.2.2.1.value)) = true :=
          Bool.and_eq_true_iff.mpr ⟨h.1,decide_eq_true h.2⟩
        simp only [rawCopies,he,pass,ite_true]; exact decode_written graph_codec _
      · simp only [graphCopies,affine_threshold_value,Int.cast_zero,add_zero]
        simpa only [mul_sub] using hgap
    · refine ⟨f,?_,fallback⟩
      have hf : (graphCheck z && decide (1/evalCoeffs c w.length ≤ z.2.2.2.value-z.2.2.1.value)) = false := by
        apply Bool.eq_false_iff.mpr; intro pass
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp pass
        exact h ⟨h₁,of_decide_eq_true h₂⟩
      simp only [rawCopies,he,hf,Bool.false_eq_true,ite_false]; exact decode_written graph_codec f
end HYM072
