import Formal.StoqMA
import Formal.Proof.DenseReduction
import Formal.Proof.VerifierAlgorithms
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Encoding Circuit Polynomial DenseRows PinRows SignedTotals Turing
theorem verifier_encoding_injective : Function.Injective VerifierCode.bits := by
  have tag : Function.Injective Gate.record := by
    intro g h e; cases g <;> cases h <;> simp_all [Gate.record]
  have integer := read_uint_code
  have record : gateRecordField.Lawful := field_pair_lawful integer (field_pair_lawful integer (field_pair_lawful integer integer))
  have nonempty : gateRecordField.NonemptyCode := by intro x; simp [gateRecordField,Field.pair,intField,uint,unarySize]
  have all : verifierRecordField.Lawful := field_pair_lawful integer (field_pair_lawful integer (field_pair_lawful integer (field_list_lawful record nonempty)))
  rintro ⟨w,c,l,g⟩ ⟨u,d,k,a⟩ eq
  have e := congrArg verifierRecordField.decode eq
  change verifierRecordField.decode (verifierRecordField.write _) = verifierRecordField.decode (verifierRecordField.write _) at e
  simp only [decode_written all,Option.some.injEq,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,e⟩ := e
  exact congrArg _ (List.map_injective_iff.mpr tag e)

theorem clean_work_acceptance (v : VerifierCode) (B : ℕ) (fit : v.Fits B) (x : EuclideanSpace ℂ (Spin (Fin v.witnesses))) :
    v.fullAcceptance x=v.acceptance x := by
  have residual (q : BankConfig v.witnesses v.coins v.selectors) : v.residual q=((v.action q).2,fun _ : ℕ => false) := by
    unfold VerifierCode.residual; congr 1; funext k; exact fit.2.2.2 q _ (Nat.le_add_right ..)
  have eq : v.fullMatrix=programAcceptance v.action := by
    classical
    ext a b
    simp only [VerifierCode.fullMatrix,programAcceptance,acceptanceEntry,residual,Prod.mk.injEq,and_true]
  rw [VerifierCode.fullAcceptance,VerifierCode.acceptance,eq]

theorem hardness_of_bravyi_hastings (bh : ∃ P : ℕ[X],StoqMAHard (generalIsingProblem P)) :
    (∃ P : ℕ[X],StoqMAHard (positiveIsingProblem P)) ∧
    (∃ P : ℕ[X],StoqMAHard (weightedProblem P)) ∧ StoqMAHard (sihProblem fixedInteraction (fun _ => 1)) := by
  obtain ⟨P,hard⟩ := bh
  have source := reduces_trans (longitudinal_gauge_reduction P) (signed_positive_reduction P)
  exact ⟨⟨_,fun B h => reduces_trans (hard B h) source⟩,
    ⟨_,fun B h => reduces_trans (reduces_trans (hard B h) source) (positive_weight_reduction _)⟩,
    fun B h => reduces_trans (hard B h) (general_TIM_unit_graph_reduction P)⟩
end HYM072
