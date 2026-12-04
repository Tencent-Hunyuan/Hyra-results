import Formal.RawOccurrenceGraph
import Formal.Proof.OccurrenceTheorem
import Formal.Proof.Precheck
import Formal.Proof.WireLength
import Formal.Proof.WireEnergy
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem occurrence_exact : occField.Exact := by
  have ui : intField.Exact := uint_decode_exact
  exact field_pair_exact unary_decode_exact (field_pair_exact (field_list_exact ui)
    (field_pair_exact (field_list_exact (field_pair_exact ui ui)) (field_pair_exact fraction_decode_exact fraction_decode_exact)))

theorem occurrence_wire_counts (w : Bits) (z : OccWire) (read : occField.decode w=some z) :
    1 ≤ w.length ∧ z.1 ≤ w.length ∧ z.2.1.length+z.2.2.1.length ≤ w.length := by
  rw [decode_exact occurrence_exact _ _ read]
  obtain ⟨n,as,es,a,b⟩ := z
  have count {α : Type} (f : Encoding.Field α) (h : ∀ x, 0 < (f.write x).length) (xs : List α) :
      xs.length ≤ (xs.flatMap f.write).length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := h x; omega
  have ha := count intField (fun i => by simp [intField,uint_size]) as
  have he := count edgeField (fun x => by simp [edgeField,Field.pair,intField,uint_size]) es
  simp only [occField,instanceField,Field.pair,Field.list,unaryField,unarySize,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem parsed_work_energy (z : OccWire) :
    let as := linearLabels z.1 z.2.1
    let es := pairLabels z.1 z.2.2.1
    occurrenceEnergy z=matrixGround (workTerms as.get+pairTerms (fun i => (es.get i).1) (fun i => (es.get i).2)) := by
  obtain ⟨n,as,es,a,b⟩ := z
  have aa : ((as.filterMap (readLinearSupport n)).map Term.matrix).sum=( (linearLabels n as).map localA).sum := by
    induction as with
    | nil => rfl
    | cons i xs ih => by_cases h : i < n <;> simp [linearLabels,readLinearSupport,h,Term.matrix,linearLabels] at ih ⊢ <;> simp [ih]
  have zz : ((es.filterMap (readPairSupport n)).map Term.matrix).sum=((pairLabels n es).map (fun p => localZZ p.1 p.2)).sum := by
    induction es with
    | nil => rfl
    | cons p xs ih =>
      by_cases h : validPair n p <;> simp only [validPair] at h <;>
        simp [pairLabels,readPairSupport,validPair,h,Term.matrix] at ih ⊢ <;> simp [ih]
  dsimp only [occurrenceEnergy,occurrenceWireTerms,occMatrix,workTerms,pairTerms]
  rw [List.map_append,List.sum_append,aa,zz]
  congr 2 <;> rw [← List.sum_ofFn]
  · exact congrArg List.sum (List.ofFn_getElem_eq_map (linearLabels n as) localA).symm
  · exact congrArg List.sum (List.ofFn_getElem_eq_map (pairLabels n es) (fun p => localZZ p.1 p.2)).symm

theorem raw_occurrence_reduction (R : ℕ → ℚ) (mono : Monotone R) (rpos : ∀ i, 0 < i → 1 ≤ R i) (w : Bits) :
    ∃ y, graphField.decode (rawOccurrenceGraph R w)=some y ∧ legalGraph y ∧
      1/occurrenceTarget R y.1 ≤ y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, occField.decode w=some z → legalOcc z → 1/R w.length ≤ z.2.2.2.2.value-z.2.2.2.1.value →
        y=simulateWire w.length z ∧ (occurrenceEnergy z ≤ z.2.2.2.1.value → wireGraphEnergy fixedInteraction y ≤ y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ) ≤ occurrenceEnergy z → (y.2.2.2.value:ℝ) ≤ wireGraphEnergy fixedInteraction y) := by
  cases pass : checkedOccurrence R w with
  | none =>
    refine ⟨(2,[],fractionOf 0,fractionOf 1),?_,?_,?_,?_⟩
    · rw [rawOccurrenceGraph,occurrence_guard_fallback _ _ _ pass]; exact decode_written graph_codec _
    · simp [legalGraph,fractionOf_value]
    · simp only [fractionOf_value,sub_zero]
      suffices H : 1 ≤ occurrenceTarget R 2 by exact (div_le_one₀ (zero_lt_one.trans_le H)).mpr H
      have lb := rpos 2 (by decide)
      have p : (1:ℚ) ≤ (1+R 2)^9 := one_le_pow₀ (by linarith)
      norm_num [occurrenceTarget,scaleDominator,reductionScaleConstant]
      nlinarith [mul_le_mul_of_nonneg_right p (by linarith : 0 ≤ R 2)]
    · intro z read leg gap
      have hr := zero_lt_one.trans_le (rpos _ (occurrence_wire_counts w z read).1)
      have ok := (occurrence_precheck_iff R w z).mpr ⟨read,leg,(by simpa [mul_comm] using (div_le_iff₀ hr).mp gap)⟩
      rw [pass] at ok; contradiction
  | some z =>
    obtain ⟨read,leg,prod⟩ := (occurrence_precheck_iff _ _ _).mp pass
    obtain ⟨hN,_,counts⟩ := occurrence_wire_counts w z read
    have hr := zero_lt_one.trans_le (rpos _ hN)
    have gap : 1/R w.length ≤ z.2.2.2.2.value-z.2.2.2.1.value := (div_le_iff₀ hr).mpr (by simpa [mul_comm] using prod)
    let as := linearLabels z.1 z.2.1
    let es := pairLabels z.1 z.2.2.1
    have hm : as.length ≤ w.length := (List.length_filterMap_le ..).trans (by omega)
    have hM : es.length ≤ w.length := (List.length_filterMap_le ..).trans (by omega)
    let R₁ := fun i : ℕ => R (max 1 i)
    have pos₁ (i : ℕ) : 1 ≤ R₁ i := rpos _ (Nat.le_max_left ..)
    have gap₁ : 1/R₁ w.length ≤ z.2.2.2.2.value-z.2.2.2.1.value := by simpa [R₁,max_eq_right hN] using gap
    have result := occurrence_to_graph w.length z.2.2.2.1.value z.2.2.2.2.value as.get
      (fun j => (es.get j).1) (fun j => (es.get j).2) R₁ (mono.comp (monotone_const.max monotone_id)) pos₁ hN hm hM gap₁
    refine ⟨simulateWire w.length z,?_,result.1,?_,?_⟩
    · simp [rawOccurrenceGraph,guardOccurrenceReduction,pass,decode_written graph_codec]
    · let y := simulateWire w.length z
      have yn : 1 ≤ y.1 := hN.trans result.2.1
      change 1/occurrenceTarget R y.1 ≤ _
      have good : 1/occurrenceTarget R₁ y.1 ≤ y.2.2.2.value-y.2.2.1.value := result.2.2.2.2.2.2.2.1
      simpa only [occurrenceTarget,R₁,max_eq_right yn] using good
    · intro z' read' _ _; have eq := Option.some.inj (read'.symm.trans read); subst z'
      refine ⟨rfl,?_,?_⟩
      · intro h; apply result.2.2.2.2.2.2.2.2.1; rwa [← parsed_work_energy z]
      · intro h; apply result.2.2.2.2.2.2.2.2.2; rwa [← parsed_work_energy z]
end HYM072
