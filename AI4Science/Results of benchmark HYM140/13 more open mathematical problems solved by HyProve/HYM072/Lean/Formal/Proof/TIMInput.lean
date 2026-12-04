import Formal.TIMInput
import Formal.Proof.TIMGraph
import Formal.Proof.TIMBits
import Mathlib.Tactic
namespace HYM072
open Encoding
theorem dense_TIM_codec : timField.Lawful ∧ timField.Exact := by
  have f : fracField.Lawful := read_fraction_code
  have hp : fracField.NonemptyCode := by intro x; simp [fracField,Fraction.bits]
  have l := field_list_lawful f hp
  have e := fraction_decode_exact
  refine ⟨?_,?_⟩
  · exact field_pair_lawful read_unary_code (field_pair_lawful l (field_pair_lawful l (field_pair_lawful l (field_pair_lawful f f))))
  · exact field_pair_exact unary_decode_exact (field_pair_exact (field_list_exact e) (field_pair_exact (field_list_exact e) (field_pair_exact (field_list_exact e) (field_pair_exact e e))))

theorem dense_TIM_raw_reduction (bound : ℕ→ℕ) (w : Bits) :
    ∃ y, graphField.decode (rawTIMToUnit bound w)=some y ∧ legalGraph y ∧ 1≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, timField.decode w=some z → z.admissible (bound w.length)=true →
        (z.energy≤z.lower → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.upper:ℝ)≤z.energy → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  have fallback : graphField.decode (graphField.write emptyUnitGraph)=some emptyUnitGraph ∧ legalGraph emptyUnitGraph ∧
      1≤emptyUnitGraph.2.2.2.value-emptyUnitGraph.2.2.1.value := by
    exact ⟨decode_written graph_codec _,by norm_num [emptyUnitGraph,legalGraph,fractionOf_value],by norm_num [emptyUnitGraph,fractionOf_value]⟩
  cases read : timField.decode w with
  | none => exact ⟨_,by simpa [rawTIMToUnit,read] using fallback.1,fallback.2.1,fallback.2.2,by simp⟩
  | some z =>
    by_cases ok : z.admissible (bound w.length)=true
    · have h := ok
      simp only [TIMWire.admissible,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨y,dec,legal,gap,yes,no⟩ := general_TIM_to_unit_graph z.bond z.transverse z.longitudinal z.lower z.upper h.1.2.2.2.1
      exact ⟨y,by simpa [rawTIMToUnit,read,ok] using dec,legal,gap,by intro z' eq _; cases eq; exact ⟨yes,no⟩⟩
    · exact ⟨_,by simpa [rawTIMToUnit,read,ok] using fallback.1,fallback.2.1,fallback.2.2,by intro z' eq hx; cases eq; contradiction⟩
end HYM072
