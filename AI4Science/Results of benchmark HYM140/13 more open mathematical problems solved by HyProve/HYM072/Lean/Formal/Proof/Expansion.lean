import Formal.Expansion
import Formal.Proof.Wire
import Formal.Proof.Rounding
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem fractionOf_value (r : ℚ) : (fractionOf r).value = r := by
  unfold fractionOf Fraction.value
  conv_rhs => rw [← r.num_div_den]
  congr 1
  cases hn : r.num <;> simp

theorem affine_threshold_value (s : ℕ) (q : Fraction) (m : ℤ) :
    (affineThreshold s q m).value = s*q.value+m := by
  have sign (n : ℤ) : (if decide (n<0) then -(n.natAbs : ℚ) else n.natAbs) = (n:ℚ) := by
    cases n <;> simp
  have hn : ((q.denominator:ℕ):ℚ) ≠ 0 := by exact_mod_cast q.positive.ne'
  let n : ℤ := s*signedNumerator q + m*q.denominator
  change (if decide (n<0) then -(n.natAbs : ℚ) else n.natAbs)/q.denominator = _
  rw [sign n]
  dsimp only [n]
  push_cast
  obtain ⟨b,u,d,h⟩ := q
  cases b <;> simp [signedNumerator,Fraction.value] <;> field_simp <;> ring

private theorem labels_in {α : Type} (s : ℕ) (xs : List (Fraction × α)) {u : α}
    (h : u ∈ repeatedLabels s xs) : ∃ q, (q,u) ∈ xs := by
  obtain ⟨⟨q,v⟩,hp,hu⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hu
  exact ⟨q,hp⟩

theorem expanded_legal (z : WeightedWire) (N : ℕ) (rb rg : ℚ)
    (h : admissibleWeights z N rb rg = true) : legalOcc (expandedWire z N) := by
  obtain ⟨n,as,zs,a,b⟩ := z
  simp [admissibleWeights,List.all_eq_true] at h
  obtain ⟨⟨⟨hg,_⟩,ha⟩,hz⟩ := h
  let m := as.length+zs.length
  let s := occurrenceScale m (b.value-a.value)
  have hn : n ≤ max (max n N) 2 := (Nat.le_max_left ..).trans (Nat.le_max_left ..)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨q,hq⟩ := labels_in s as hu
    exact ((ha q u hq).1).trans_le hn
  · intro e he
    obtain ⟨q,hq⟩ := labels_in s zs he
    obtain ⟨h₁,h₂,h₃,_⟩ := hz q e.1 e.2 hq
    exact ⟨h₁.trans_le hn,h₂.trans_le hn,h₃⟩
  · change (affineThreshold s a m).value < (affineThreshold s b (-(m:ℤ))).value
    simp only [affine_threshold_value,Int.cast_natCast,Int.cast_neg]
    have hgap := output_thresholds m a.value b.value (by linarith)
    change _ ≤ (s*b.value-m)-(s*a.value+m) at hgap
    linarith

theorem raw_expansion_legal (rb rg : ℕ → ℚ) (B : ℕ) (hB : 0 < B) (w : Bits) :
    ∃ z, occField.decode (rawExpansion rb rg B w) = some z ∧ legalOcc z := by
  unfold rawExpansion
  cases hh : weightedField.decode w with
  | none =>
    exact ⟨_,decode_written occurrence_codec _,by simp [legalOcc,fractionOf_value,hB]⟩
  | some z =>
    by_cases h : admissibleWeights z w.length (rb w.length) (rg w.length) = true
    · simp only [if_pos h]; exact ⟨_,decode_written occurrence_codec _,expanded_legal _ _ _ _ h⟩
    · simp only [if_neg h]; exact ⟨_,decode_written occurrence_codec _,by simp [legalOcc,fractionOf_value,hB]⟩
end HYM072
